# 06 — Rust Crates: Contracts, Policy, Operads, Epistemic Immune System, Prompt Civilization, WDP, Math, Quantum & Search Kernels

## 1. Header Block

- **AuthorityEffect:** None.
- **Milestone:** M4 (`omega_engine/crates_rs/` platform, operad, immune, prompt civilization, WDP, quantum/MUB, and exact math/search crates)
- **Source Baselines:**
  - `anomalon` `main` (`ea049b0a`): read from the pinned review mirror at `omega_engine/crates_rs/`. Tagged `[MAIN_ea049b0a]` where contrasted with local WIP.
  - Local `anomalon` WIP (`ac437050` + dirty working tree, 11 commits behind `main` `ea049b0a`): inspected on the 7 M4-scoped modified files under `omega_engine/crates_rs/` (`omega_contracts/src/authorization_basis.rs`, `omega_engines/src/licensed_commit.rs`, `omega_policy/Cargo.toml`, `omega_policy/src/custody_manifest.rs`, `omega_policy/src/lib.rs`, `tests/omega_policy/custody_manifest_falsification.rs`, `tests/omega_policy/licensing_boundary_holes.rs`, plus `Cargo.lock` adding `hmac` for `omega_policy`). Tagged `[LOCAL_WIP]`.
- **Workspace & Coverage Accounting:**
  - **20 manifest crates** assigned to M4 from `crates_rs_related.txt`: `1,166` files (`omega_contracts` [106], `omega_policy` [15], `omega_certifiers` [13], `omega_terminalizers` [3], `omega_state` [24], `omega_pipelines` [11], `omega_engines` [41], `omega_local_green_global_red_lggr` [29, Cargo package `omega_epk`], `omega_operad_canon` [9], `omega_operad_theory` [37], `omega_operads` [15], `pfp_operads` [171], `omega_epistemic_immune_system` [24], `pfp_immune` [5], `omega_prompt_civilization` [33], `omega_prompt_workbench` [22], `omega_wdp` [238], `omega_wdp_action_host` [2], `omega_quantum_physics` [203], `omega_mub` [165]).
  - **15 transitive workspace crates** from `omega_engine/crates_rs/Cargo.toml`: `765` files (`constants` [3], `omega_types` [103], `omega_kernel` [15], `omega_functional` [41], `omega_solvers` [69], `omega_linear_algebra` [83, Cargo package `linear_algebra`], `omega_homology` [129], `omega_holonomy` [13], `omega_sheaf_theory` [23], `omega_number_theory` [38], `omega_lifts` [17], `omega_category_theory` [173], `omega_homotopy_type_theory` [24], `omega_majorana` [25], `omega_measurement` [9]).
  - **9 additional in-scope workspace crates**: `214` files (`omega_finite_probability` [17], `omega_combinatorics` [9], `omega_general_relativity` [49], `omega_fusion_categories` [12], `omega_lie_theory` [20], `omega_higher_category_theory` [20], `omega_chemistry` [54], `omega_language_census` [6], `omega_search` [27]).
  - **Corresponding integration test directories** (`omega_engine/crates_rs/tests/<crate>/` across 39 populated M4 test directories; 5 crates — `omega_operad_canon`, `pfp_operads` [which stores tests inside `omega_engine/crates_rs/pfp_operads/tests/`], `pfp_immune`, `omega_wdp_action_host`, and `omega_language_census` — have no sibling `tests/<crate>/` directory): `1,196` files.
  - **Total M4 explicit inventory:** **44 crates**, **2,145 crate files**, **1,196 test/fixture files**, **`3,341` files total**.
  - **Explicitly excluded leaf domain scaffolds (3 crates, 156 files):** `omega_biology` (48 crate files + `omega_engine/crates_rs/tests/omega_biology/scaffold_not_certified.rs`), `omega_economics` (64 crate files + `omega_engine/crates_rs/tests/omega_economics/scaffold_not_certified.rs`), and `omega_machine_learning` (41 crate files + `omega_engine/crates_rs/tests/omega_machine_learning/scaffold_not_certified.rs`). These three remain uncertified leaf domain scaffolds outside the M4 deep-review scope.

---

## 2. Architectural & Dependency Map

### 2.1 Layered Crate Topology

The 60-member Cargo workspace (`omega_engine/crates_rs/Cargo.toml`) compiles with `overflow-checks = true` in release profile and organizes the 44 M4 crates into five conceptual strata:

1. **Tier 0 Substrate & Canonical Vocabularies:**
   - `omega_kernel` (`Exact` rationals, domain-separated `Digest`, `ObserverId`, `ObligationLedger`, `Interval`, `OperationLimits`) — workspace-dep-free substrate.
   - `constants` (`numeric_constants` float tolerances + `ExactDecimalScale` up to 38 places) — workspace-dep-free.
   - `omega_combinatorics` (budgeted permutations, partitions, Cartesian words, finite geometries, MUB configurations, Weyl systems) — workspace-dep-free.
   - `omega_category_theory` (`Category`, `Adjunction`, `Monad`, `Monoidal`, `FiniteContinuation`, plus stale `src/mod.rs` warning in `Cargo.toml`) — workspace-dep-free.
   - `omega_homotopy_type_theory` (finite HoTT spine, `primitive_difference`, `presentation_difference`, merged former `omega_engine_native_hott`) — workspace-dep-free.
   - `omega_operad_canon` (`OPERAD_TYPES`, `OPERAD_COLOURS`, `DdcOp` SSOT) — depends only on `omega_types`.
   - `omega_language_census` (Rust:Python line-ratio budget gate) — workspace-dep-free.
   - `omega_chemistry` (uncertified domain scaffold + `ion_filter` search) — workspace-dep-free.
   - `omega_types` (shared IDs, hashes, `AuthorityEffect`, `Outcome`, `Refusable`, `ExactDomain`, `DetectorCapacityEvidence`, `ddc_op`) — depends on `omega_kernel`, `omega_functional`, `omega_policy`.

2. **Exact Arithmetic, Linear Algebra, Topology & Representation Theory:**
   - `omega_linear_algebra` (package `linear_algebra`: `BasicMatrix`, `ExactRowReduction`, Smith normal form, LDLT, Pfaffian, Regge exact, `semiring_lumpability`) -> `omega_category_theory`, `omega_combinatorics`.
   - `omega_number_theory` (`BigRational`, cyclotomic fields `Cyc5`..`cyclotomic120`, `Polynomial`, `Quadratic`, `RealEmbedding`, `FiniteField`, `BinaryField`, `CharacterSums`) -> `linear_algebra`, `omega_kernel`, `omega_combinatorics`.
   - `omega_finite_probability` (`Fin n`, `Simplex`, `StochasticMap`, `MarkovChain`, `LogForm` prime-log entropies, `Majorization`, `ClassicalInstrument`) -> `omega_number_theory`, `linear_algebra`, `omega_kernel`.
   - `omega_fusion_categories` (`FusionRing`, `FusionCategory`, `Braided`, `Modular`, `YangBaxter`, `BraidGroup`, `su2_level`) -> `linear_algebra`, `omega_number_theory`.
   - `omega_lie_theory` (`FiniteGroup`, `Cayley`, `Clifford`, `Su2`, `SuN`, `Lorentz`, `Heisenberg`, `WeylOperators`, `LieAlgebra`) -> `omega_category_theory`, `omega_number_theory`, `linear_algebra`.
   - `omega_homology` (chain/cochain complexes, `cycle_basis`, `f2_cohomology`, `simplicial`, `homological_perturbation`, `permutohedral`, plus best-effort TDA shells) -> `omega_number_theory`, `linear_algebra`, `omega_homotopy_type_theory`, `omega_functional`.
   - `omega_holonomy` (cell complexes, `Connection`, `CurvatureEngine`, `HolonomyEngine`, `ConnectionLaplacian`, `signed_transport`) -> `omega_kernel`, `omega_homology`, `linear_algebra`.
   - `omega_higher_category_theory` (bicategory pentagon/triangle `coherence`, middle-four `exchange`, `operadic_nerve` quasi-categories, dendroidal sets) -> `omega_kernel`.
   - `omega_functional` (`Phi1Functional`, `Phi2Functional`, `Phi3Functional`, `Phi4Functional`, `Gamma2Functional`, `XiFunctional`, `MubFeasibilityWallFunctional`) -> `omega_number_theory`, `linear_algebra`, `omega_kernel`.
   - `omega_measurement` (`MeasurementEnvelope`, `MeasurementAccessRule`, `QuantityRatio`) -> `omega_kernel`, `omega_types`.

3. **Domain Physics & MUB Crates:**
   - `omega_general_relativity` (2D/4D finite Regge calculus, `exact_regge`, dihedral angles, Schlafli, LQG/CDT scaffolds) -> `omega_homology`, `omega_holonomy`, `omega_number_theory`, `linear_algebra`, `omega_lie_theory`.
   - `omega_majorana` (GF(2) Majorana parity diagnostic complexes, `tetron`, `braid_action`, `gf2_terminalizer`, `packet_wall`) -> `linear_algebra`, `omega_number_theory`, `omega_lie_theory`, `omega_functional`.
   - `omega_quantum_physics` (finite QM, Born rule, channels/instruments, stabilizer codes, Bell/CHSH, contextuality, MUB projections, Dirac/Jordan/Lie representations) -> exact foundation crates.
   - `omega_mub` (d=6 MUB cover verifiers, SDP moment ledgers, Karlsson/Haagerup/Tao/Szollosi charts, Weyl-Heisenberg covers, PyO3 `cdylib` bindings).

4. **Governance, Verification, Solvers, Pipelines & Runtime:**
   - `omega_policy` (admissibility `evaluate`, `ActionLicense`, `LicensingBoundary`, `custody_manifest` two-tier SHA-256 & Zenodo/Lean4 axiom gates).
   - `omega_contracts` (build-time `omega.contract.v1` + council BCNF validator, `TrustStore`, `ConsistentAuthorizationCut`, `ThreeRoleReceipt`, `CheckedPacketCertificateV1`, host promotion boundary). Explicitly forbids depending on `omega_replay` (`SG-LAYER-001`).
   - `omega_certifiers` (`MASTER_TRACEABILITY_REGISTRY` catalog, `Phi1CertificateMetadata` pinned SHA-256 Lean bindings).
   - `omega_terminalizers` (`PointedObstructionClassifier`, FOC-T3 partition `(phi, gamma)`).
   - `omega_local_green_global_red_lggr` (package `omega_epk`: `lggr_engine` formal exponents over `Q`, `lggr_v` rank soundness, `lggr_vi` Gram probing, `adequacy`). Must never depend on `omega_solvers` (acyclic boundary noted in `omega_solvers/Cargo.toml`).
   - `omega_solvers` (exact simplex, Farkas, network simplex, Gomory-Hu, Hodge rational decomposition, SAT DPLL/UNSAT core, Mayer-Vietoris, CRN deficiency, `router_plan_grammar`, `solver_cohomology_simplicial_l1`).
   - `omega_sheaf_theory` (Alexandrov sites, Cech `H^0`/`H^1`, presheaf equalizers, empirical presheaf, `epistemic_observer`, `finite_report_gluing`).
   - `omega_search` (`SearchTraceStep`, `PhiDescentBeamSearch` rayon parallel search, MCTS/SA/GA/CSP modules, stubbed `beam.rs`).
   - `omega_wdp` (Witnessed Difference Programme: 9-layer CODA stack, `coda::coda_gtla::evaluate_exact`, 19L57G1 Genesis bridges, DDC parser/move network, institutional/IC kernels) + `omega_wdp_action_host` (2-file action host binary).
   - `omega_lifts` (`LiftAdjunction`, `LiftLicense`, cycle lifts, `level_engine`).
   - `omega_state` (`task_admission`, `sprint_governance`, `coda_gtla_protocol` 12-stage ordering, witness receipt DAG).
   - `omega_pipelines` (`coda_gtla` 5-stage MNF evaluator, `coda_gtlanf` L/I/T markers, `kleisli` `Refusable`, `rewrite_scheduler` strict `(Phi1, Gamma2)` descent).
   - `omega_engines` (`licensed_commit`, `obstruction_runtime` candidate-search `f64`, `quantum::prompt_density`, `AccountedSearch`, parked `src/prompt_intake_engine.rs.parked`).

5. **Operads, Epistemic Immune System & Prompt Civilization:**
   - `omega_operad_theory` (5-tier mathematical operads + byte-compatible `kernel` of higher operads + optional `pyo3` module `omega_operad_theory_rs`).
   - `omega_operads` (workflow quotienting, `skill_garden` cull policy, `operad_runtime` planar inventory normalizer, port-based `immune_guards`).
   - `pfp_operads` (self-contained JSON CLI binary `pfp_operad`, 42 workflow families `wf06`–`wf49`, `Guard`, `Ledger`, `repair`/`Workshop`, `exact`, `families/immune.rs`).
   - `omega_epistemic_immune_system` (EIS 4-gate protocol, `pfp_turn_loop`, DSSE/Ed25519 `capability_registry` & `authorization_envelope`) + `pfp_immune` (CLI binary `pfp_immune`).
   - `omega_prompt_civilization` (`PromptGenomeV1`, `PromptFitnessV1`, `rank` inverse PageRank, `lamarckian`, `pharmacy`, `genealogy`, `forge`, `immune/`) + `omega_prompt_workbench` (clause-slot homology/frustration + byte-feature density workbench).

### 2.2 FFI, PyO3, and Binary Seams

- **PyO3 / `cdylib` Footprint:** Only **two** crates across the entire `crates_rs` workspace declare `pyo3` in `Cargo.toml`, and only **one** declares `cdylib`:
  1. `omega_engine/crates_rs/omega_mub/Cargo.toml` (lines 55–58) declares `[lib] name = "omega_mub"`, `path = "src/lib.rs"`, `crate-type = ["rlib", "cdylib"]` (with `src/python.rs` exposing MUB cover/verification entrypoints).
  2. `omega_engine/crates_rs/omega_operad_theory/Cargo.toml` (lines 9–31) declares `pyo3 = { version = "0.29", optional = true }` and features `python = ["dep:pyo3"]`, `extension-module = ["pyo3/extension-module"]` with `[lib] path = "src/lib.rs"`, **no** `crate-type = ["rlib", "cdylib"]`, and **no** `[lib] name = "omega_operad_theory_rs"` (`omega_operad_theory_rs` is only the `#[pymodule]` function name in `omega_engine/crates_rs/omega_operad_theory/src/python.rs` line 136).
- **Python `omega_engine_pfp/ffi.py` Seam:** `omega_engine_pfp/ffi.py` (1–695) wraps `omega_engine_operating_system.adapters.rust_host.ffi.RustSymbolGameHost` (`omega_symbol_game` binary, reviewed in M3) across ~30 `invoke`/`invoke_runtime` actions (`canonical_wire`, `exact_determinant`, `exact_solve_l1_primal_dual`, `functional_evaluate`, `ddc_verify_tape`, `prime_admit`, `lggr_classify`, `lggr_soundness`, `pharmacy_detect`, `verify_phi1_form`, `stabilizer_solve`, `lean_scan_sources`, `lean_audit_report`, `cochain_evaluate`, etc.). Notably, **`omega_engine_pfp/ffi.py` does NOT invoke the `pfp_operad` or `pfp_immune` CLI binaries directly**, and `pfp_operads` has no PyO3 module.
- **Standalone CLI Binaries in M4:**
  - `pfp_operad`: `omega_engine/crates_rs/pfp_operads/src/bin/pfp_operad.rs` (45–123) reads JSON from **file path CLI arguments** (`fs::read_to_string`, not `stdin`) across subcommands `laws`, `check`, `envelope`, `judge`, `mining`, `typing`, `grounding`, `reuse`, `witness`, `trial`, `witness-turn`, `run`, `version`, `repair`, `ledger` (`verify`/`admitted`/`append`/`load`/`loaded`/`trial`), and `family` (`list`/`next`/`judge`), with **no** top-level `immune` subcommand (`families::immune` runs under `family next` / `family judge`).
  - `pfp_immune`: `omega_engine/crates_rs/pfp_immune/src/main.rs` (`screen`, `decide`, `taint`, `select`, `exclusion` subcommands).
  - `omega_language_census`: `omega_engine/crates_rs/omega_language_census/src/main.rs` (Rust:Python budget checker).
  - `omega_wdp_action_host`: `omega_engine/crates_rs/omega_wdp_action_host/src/main.rs` (55-line WDP action host CLI).
  - `omega_epistemic_immune_system`: binary target for registry signing (`tests/omega_epistemic_immune_system/registry_signing_cli.rs`).
  - **Missing `[[bin]]` wiring:** `omega_engine/crates_rs/omega_chemistry/src/ion_filter_cli.rs` exists with `fn main()`, but `omega_engine/crates_rs/omega_chemistry/Cargo.toml` defines no `[[bin]]` target and `omega_engine/crates_rs/omega_chemistry/src/lib.rs` does not expose `ion_filter_cli`.

---

## 3. Subsystem-by-Subsystem Deep Notes

### 3.1 Operads Ecosystem (`pfp_operads`, `omega_operad_canon`, `omega_operad_theory`, `omega_operads`)

- **`omega_operad_canon`** (`omega_engine/crates_rs/omega_operad_canon/src/lib.rs`): Single source of truth for static operad vocabularies (`OPERAD_TYPES` across 6 `Family`s, 10 `OperadColour`s) and re-exports `omega_types::ddc_op::DdcOp`. Checked by both `omega_operad_theory` and `pfp_operads`.
- **`omega_operad_theory`** (`omega_engine/crates_rs/omega_operad_theory/src/lib.rs`, `omega_engine/crates_rs/omega_operad_theory/src/kernel/mod.rs`, `omega_engine/crates_rs/omega_operad_theory/src/python.rs`):
  - Separates mathematical operad theory (5-tier hierarchy) from the byte-compatible estate kernel (`kernel/`), whose stated contract is digest parity (`canonical_id`, `InputPermutation`, `ReindexedTerm`, `normalize_term`) with Python fixtures (`tests/omega_operad_theory/canonical_parity.rs`).
  - `kernel/mod.rs` also carries an injected `ReindexBijection` witness block tagged `l4-production-boundary:v1`, while `src/python.rs` mixes PyO3 bindings with an unused `BoundaryRecordc36100d7` stub.
- **`omega_operads`** (`omega_engine/crates_rs/omega_operads/src/lib.rs`, `workflow_quotient.rs`, `operad_runtime.rs`, `skill_garden.rs`, `immune_guards.rs`):
  - `workflow_quotient.rs`: Implements `WorkflowStageSpec` (colour-typed non-empty stages) and `TreeCompositionWitness::verify_sequential`, collapsing adjacent identical idempotent stages ($A \circ A \equiv A$) while preserving noncommuting order ($A \circ B \neq B \circ A$) and checking sequential associativity.
  - `operad_runtime.rs`: Normalizes bounded planar skill inventories (`Inventory`, `Skill`, `Op`, `Guard`) through `omega_operad_theory::kernel::terms::normalize_term` and `ReindexedTerm` (`InputPermutation`).
  - `skill_garden.rs`: Nomination-only skill archival policy (`Policy`, calendar date `YYYY-MM-DD` validation, `max_candidate_fraction` finite `[0, 1]`), explicitly performing zero filesystem effects.
  - `immune_guards.rs`: Port-based `immune_guarded_substitute` and `allosteric_consensus_substitute`, preventing `BoundaryRecordea7c2de5`-style self-mutation outside port validation.
- **`pfp_operads`** (171 files; `omega_engine/crates_rs/pfp_operads/Cargo.toml`, `src/lib.rs`, `src/bin/pfp_operad.rs`, `src/host.rs`, `src/families.rs`, `src/ledger.rs`, `src/learning.rs`, `src/repair.rs`, `src/workshop.rs`, `src/envelope.rs`, `src/grounding.rs`, `src/judge.rs`, `src/mining.rs`, `src/exact.rs`, `src/term.rs`, `src/families/sealed.rs`, `src/families/immune.rs`, `src/families/cochain.rs`, `src/families/layer4.rs`, `src/families/layer5.rs`, `src/families/layer678.rs`, `src/families/wf*.rs`):
  - Standalone JSON-RPC-like CLI host (`pfp_operad`) covering 42 workflow families (`wf06`–`wf49`). Depends on `core_operad_canon` (`omega_operad_canon`), `num-bigint`, `num-rational`, `sha2`, `serde_json`, `regex`, and `hex`, with no dependency on `omega_operads`, `omega_operad_theory`, or `omega_epistemic_immune_system`.
  - **Exactness & Refusal Discipline:** `exact.rs` computes `BigRational` matrices and exact `rref`/`rank` over `Q` (refusing decimal points, exponents, `+` signs, spaces, or zero denominators). `judge.rs` evaluates `integer_sum_v1` via digit-only `BigInt` (`{"total": n}`), refusing floats/exponents like `17.0`. `term.rs` checks `Colour` against `canon_values` (`operad_colour`, `prompt_colour`, `task_value_colour`) and evaluates closed executable bodies (`Identity`, `Sum`, `Product`, `Difference`, `Pack`, `SumList`, `Opaque`) with checked 64-bit arithmetic (`OVERFLOW` on overflow).
  - **Unusual LLM Elicitation, Anti-Leak & Grounding Strategies:**
    - `families/sealed.rs`: Sealed-answer leak guard (`Guard`) inspects candidate/model strings for any 4+ character substrings of sealed reference values or word-boundary `ANSWER_KEYS` leaks.
    - `mining.rs`: Pre-mining screen refuses any JSON reply carrying a `\d` digit outside a verified verbatim `Quote` (`found_in` source text), preventing answer smuggling prior to solver execution.
    - `grounding.rs`: Enforces grounded slot restatement for `integer_sum_v1` (`concrete_spans`, `instantiated_arguments`, `parameter_bindings`, `preservation_obligations`) against the public input values (`UNBOUND_INTEGER_LIST_OPERATION`, `PUBLIC_BINDING_OR_DECLARED_CONSTRAINT_MISMATCH`).
    - `envelope.rs`: Binds free-text operad candidates to `TaskValueColour` (`Integer`, `IntegerList`) and licensed signature `integer_list_sum`, keeping unverified free-text meaning distinct from host-executable operations.
    - `families/wf49.rs`: Multi-lane query-preservation campaign across three input dialects (`json` `{A, b}`, `augmented` `{rows}`, `columns` `{cols, rhs}`) and stages using SHA-256 `seal_chain` heads (`Previous seal head: ...`), checking decoded query equivalence across dialects.
    - `ledger.rs`: Hash-chained evaluation ledger enforcing `SPLIT_OVERLAP` and `NOT_EARNED` custody invariants.
    - `repair.rs` & `workshop.rs`: 6-stage CREIMT repair pipeline backed by `Workshop` (creates a separate read-only copy in an isolated run `workspace`, scrubs 12 Git/Python environment variables such as `GIT_DIR`, `GIT_INDEX_FILE`, `PYTHONPYCACHEPREFIX`, pins `PYTHONDONTWRITEBYTECODE=1` and `GIT_CONFIG_NOSYSTEM=1`, caps source files at `MAX_SOURCE_BYTES = 2 MiB`, hashes full stdout/stderr via SHA-256 while retaining `HEAD_BYTES = 4096`).
    - `families/immune.rs`: Self-contained 348-line immune subsystem inside `pfp_operads` (screening, two-signal `decide`, branch-and-bound independent set `support` up to size 32) decoupled from `omega_epistemic_immune_system`.

### 3.2 Epistemic Immune System (`omega_epistemic_immune_system`, `pfp_immune`, `omega_prompt_civilization::immune`)

- **`omega_epistemic_immune_system`** (24 crate files + 24 `tests/omega_epistemic_immune_system/` files):
  - **EIS 4-Gate Protocol (`AuthorityEffect: None`):**
    1. `ThymusGate` (`src/thymus.rs`): Central tolerance negative selection against a SHA-256-hashed self-panel; any match returns `ThymusVerdict::SelfReactive` and rejects the candidate. Supports raw regex (`DefaultRegexMatcher`) and `NormalizedMatcher` (`src/normalization.rs`) with `MAX_SAFE_PATTERN_CHARS = 256`.
    2. `Formulary` (`src/formulary.rs`): Legacy metadata-only candidate registry (`ONLY_CANDIDATE_CAN_BE_REGISTERED_IN_FORMULARY`, `AdmissionReceiptV1`), explicitly documenting that caller receipt strings do not authenticate a signer or bind rule bytes at lookup.
    3. `TwoSignalDangerGate` (`src/danger_gate.rs`, `IMMUNE-002`): Enforces the four-part conjunction `Admitted` status + Signal 1 (`Regex` detector match) + Signal 2 (`IndependentDangerSignal`: `NonZeroDualityGap`, `FloatInExactChannel`, `InvalidSignature`, `BoundaryLeakageDetected`, `TestRegressionObserved`, `UnmechanizedProofClaim`, `AdversarialPromptInfiltration`). Signal 1 alone yields `HoldUncorroborated` (`TWO_SIGNAL_CONJUNCTION_UNSATISFIED_NO_INDEPENDENT_DANGER`), blocking `TWO_SIGNAL_COLLAPSE`.
    4. `AllostericConsensusGate` (`src/allostery.rs`): Exact `BigRational` Hill-equation consensus over keyed sensors (`HillParameters` with coefficient in `1..=16`, `constant > 0`, `MAX_EXACT_BITS = 256`), refusing non-exact JSON inputs (`{"not_exact": "<type>"}` -> `NOT_EXACT`).
    5. `TregSupervisor` (`src/regulation.rs`): Suspends admitted detectors when false-discovery proportion $\text{FP} / (\text{TP} + \text{FP})$ strictly exceeds threshold (`max_false_discovery_proportion`, default `1/10`, `min_samples = 10`), using `BigUint` 129-bit cross-multiplication to prevent `u128` truncation.
  - **Cryptographic Custody & Python Turn-Loop Parity:**
    - `capability_registry.rs` & `authorization_envelope.rs`: Ed25519 / DSSE signed capability envelopes (`omega-capability-registry/v1`, `omega-authorization/v1`), enforcing `N11`/`N12`/`N16`/`N26` and `D7` (`test-only/` prefix containment).
    - `pfp_turn_loop.rs`: Rust twin of the Python turn-loop kernel (`MAX_HILL_COEFFICIENT = 1024`), cross-checked against `tests/omega_epistemic_immune_system/fixtures/pfp_immune_turn_loop_golden.json`.
- **`pfp_immune`** (`omega_engine/crates_rs/pfp_immune/src/main.rs`, `src/lib.rs`, 5 files total):
  - CLI entrypoint (`pfp_immune <screen|decide|taint|select|exclusion>`) bridging `omega_epistemic_immune_system` and `omega_prompt_civilization`.
  - `handle_decide` evaluates Hill consensus using exact `BigRational`.
  - `handle_taint` validates `omega.lineage.edge.v1` SHA-256 witnesses on inheritance edges (`DirectMutation`, `Repair`, `Retry`), intentionally skips `RetrievedPrecedent`, refuses the test placeholder `sha256:causal_witness_ok`, and rejects cyclic graphs (`LINEAGE_CYCLE_REFUSED`).

### 3.3 Prompt Civilization & Prompt Workbench (`omega_prompt_civilization`, `omega_prompt_workbench`)

- **`omega_prompt_civilization`** (33 crate files + 18 `tests/omega_prompt_civilization/` files):
  - **Immutable Genomes & Protected Spans (`record.rs`, `mutation` / `lib.rs`):** `PromptGenomeV1` hashes sorted JSON payloads prefixed `omega-prompt-genome-v1:`, carries `CustodyTier` (`Wild`..`Revoked`), `ProtectedSpanV1` byte ranges, and `ParentLinkV1` witness digests. `PromptMutationEngineV1` rejects edits overlapping protected spans (`PROTECTED_SPAN_MUTATION_REFUSED`), enforcing `F-GENOME-01`..`03`.
  - **Receipt-Bound Fitness & Pareto Selection (`fitness.rs`):** `PromptFitnessV1` enforces `F-SELECT-01` (front ordering + tiebreak, no composite scalar), `F-SELECT-03` (receipts bound to declared obligation), and `F-RES-06` (syntax-only output increments `valid_refusals`, yielding `0` `task_success_credit`). Untrusted `record_verifier_result` emits `not_triggered += 1` rather than task credit.
  - **Exact Inverse PageRank (`rank.rs`):** Exact `BigRational` solver and verifier over `CitationGraph` (`DEFAULT_ALPHA = 17/20`), reconstructing $P_\leftarrow$, rejecting forged matrices or zero vectors (`F-RANK-02`), and reporting `BudgetExhausted` honestly (`F-RANK-03`). Includes deterministic `SovereignPrng` (SplitMix64).
  - **Lamarckian Retro-Inheritance (`lamarckian.rs`):** `CochainResidualV1` enforces regex-checked `p/q` rationals (`phi1`, `gamma2`, `xi`) with monotonic reduction (`delta_phi1 <= 0`) and geometric hop attenuation $w = (1/2)^d$ for $1 \le d \le 10$ (evaporated beyond depth 10).
  - **Anti-Skill Pharmacy (`pharmacy.rs`):** 12 deterministic `FailureClass` detectors (`SelfCertification`, `FakeReceipt`, `ConclusionPreload`, `SchemaSemanticLaundering`, `TheoremNameLaundering`, `OptimalityHallucination`, `ComplexityHallucination`, `BranchDropExhaustion`, `PersonaAuthorityLeak`, `PrivateCotDependency`, `VersionDuplication`, `DetectRepairCoupling`), strictly separating detection from repair (`DetectRepairCoupling`) and routing authority violations to `Disposition::Refuse`.
  - **Genealogy, Ecological Reserves & Governance (`genealogy.rs`, `forge.rs`):** `LineageGraphV1` caps depth at 5, refuses cycles, and checks `omega.lineage.edge.v1` SHA-256 witnesses. `PopulationPolicyV1::allocate_reserves` partitions capacity 60/30/10 via exact largest-remainder allocation. `MetaProposalRegistryV1` enforces `GV-05` (future-epoch-only enactment). `immune/` provides an 8-module OEEIS kernel (`AdmittedHillQuorum`) plus a `RationalSpend` witness stub.
- **`omega_prompt_workbench`** (22 crate files + 14 `tests/omega_prompt_workbench/` files):
  - Builds over `omega_symbol_game_runtime`, `omega_prompt_civilization`, `omega_engines::quantum::prompt_density`, `omega_homology`, and `omega_number_theory` (`src/catalog/workbench_ops.v1.json`).
  - **`topology.rs`:** Constructs a clause-slot simplicial complex from prompt clauses, computes exact Betti numbers via `omega_homology`, builds a GF(2) `F2ChainComplex` for signed frustration, and applies `vertex_flip` gauge transformations.
  - **`quantum.rs` (1,816 lines) & `prepare.rs` (917 lines):** Computes byte-feature prompt density across regimes `R1`, `R2`, `R4`, `R5a`, `R5b` with exact rational `log2_enclosure` and zero float tokens in exact paths.
  - **`check.rs` (1,365 lines):** Isolates unknown/extra fields and refuses 24 `SELF_AUTHORITY_KEYS` in candidate prompt packets.

### 3.4 Contracts, Policy, Certifiers & Terminalizers (`omega_contracts`, `omega_policy`, `omega_certifiers`, `omega_terminalizers`)

- **`omega_contracts`** (106 crate files + 32 `tests/omega_contracts/` files):
  - **Compile-Time Corpus & BCNF Gate (`build.rs`):** Every compilation runs `omega.contract.v1` schema loading, `audit::audit` binding audit, pilot spec enforcement (`PILOT_BINDING_REFUSED` fails build on pilot discrepancies; other crates warn), `verify_projected_corpus`, and `check_council_canon` (duplicate keys, undeclared FDs, and BCNF violations fail compilation).
  - **Layer Separation (`Cargo.toml` / `src/lib.rs`):** Explicitly prohibits depending on `omega_replay` (`SG-LAYER-001`).
  - **Authorization Basis (`src/authorization_basis.rs`) — `[MAIN_ea049b0a]` vs `[LOCAL_WIP]`:**
    - In `[MAIN_ea049b0a]`, `TrustStore` used BLAKE3 keyed MACs for `LeaseStore`/`LandingFence`/`Lander`, while `SourceObservation::new` allowed unauthenticated construction and `ConsistentAuthorizationCut::construct(t1, t2)` did not re-verify source attestations or bind `candidate_sha`, `base_sha`, `sealed_commit_sha`, and `modified_paths_digest`.
    - In `[LOCAL_WIP]`, `SourceObservation::new` is removed; `TrustStore::register_source_key` and `verify_source_attestation` (domain `omega.source-attestation.v1`) are required; `ConsistentAuthorizationCut::construct` takes `&TrustStore`, enforces `observed_at_epoch` within transcript bounds, and binds `modified_paths_digest` (`omega.modified-paths.v1`); `SingleUseStepPermit` becomes non-`Clone` with private fields and consuming `consume(self)`.
  - **Three-Role Authority & Dormant Host Promotion (`src/three_role_authority.rs`, `src/certificate_promotion.rs`):**
    - `three_role_authority.rs` enforces pairwise distinctness of `(proposer, evaluator, authorizer)` and certificate-backed roots (`StandingBasis::Certificate` vs `Prose`), noting `identity_binding_caveat`.
    - `certificate_promotion.rs` strictly enforces `AuthorityEffect::None` on `CheckedPacketCertificateV1`, reserving `CertifiedAuthority` creation behind a private opaque host capability with no public constructor.
  - **Workspace-Root Shared `include!` Helpers (`contract_shapes_build.rs`, `jcs_subset.rs`):**
    - `omega_engine/crates_rs/contract_shapes_build.rs` provides the single shared build-time contract-shape drift checker `include!`d by `omega_engine/crates_rs/omega_symbol_game/build.rs` and `omega_engine/crates_rs/omega_symbol_game_runtime/build.rs` (while `omega_contracts/build.rs` runs its own corpus and council-canon validator).
    - `omega_engine/crates_rs/jcs_subset.rs` provides the shared single-pass canonical JSON subset serializer/screener (`Jcs`, `Limits`, `ScreenFailure`) `include!`d by `omega_engine/crates_rs/omega_kernel/src/jcs.rs`, `omega_engine/crates_rs/omega_policy/src/jcs.rs`, `omega_engine/crates_rs/omega_types/src/jcs.rs`, `omega_engine/crates_rs/omega_symbol_game/src/jcs.rs`, and `omega_engine/crates_rs/omega_woland/src/jcs.rs`.
- **`omega_policy`** (15 crate files + 10 `tests/omega_policy/` files):
  - **Licensing Boundary (`src/lib.rs`) — `[MAIN_ea049b0a]` vs `[LOCAL_WIP]`:**
    - Re-parses exact `Decimal` strings (`phi_pre`, `phi_post`, `gamma2`) rather than trusting caller booleans and refuses `phi_post == 0` without a witness (`ZeroWithoutWitness`, `Malformed`).
    - In `[MAIN_ea049b0a]`, `LicensingBoundary::mint(&proposal, &[])` accepted an unauthenticated `TransitionProposal` directly.
    - In `[LOCAL_WIP]`, `omega_policy/Cargo.toml` adds `hmac = "0.12"`, and `src/lib.rs` introduces `EvaluatorKeyStore` (`register`, `certify` checking `witness_digest == Sha256(witness_artifact)` + HMAC-SHA256 `omega.evaluator-certificate.v1`, `evidence_holds`), `CheckedPacket`, and `LicensingError::UnauthenticatedEvidence`. `LicensingBoundary::mint(&self, keys: &EvaluatorKeyStore, packet: &CheckedPacket)` authenticates the certificate before calling `evaluate`.
  - **Custody Manifest Verifier (`src/custody_manifest.rs`) — `[MAIN_ea049b0a]` vs `[LOCAL_WIP]`:**
    - Validates `MANIFEST.sha256` and `SHA256SUMS` two-tier parity, CRLF/BOM line-ending rules, `zenodo_metadata.json`, and Lean 4 `axiom_report.txt` header/declaration totals.
    - `[LOCAL_WIP]` closes four bypasses (tested in `tests/omega_policy/custody_manifest_falsification.rs`): (1) `normalize_package_relative` + symlink refusal in `verify_indexed_entries_on_disk`, (2) `reject_undeclared_files` via `collect_regular_files`, (3) empty-manifest refusal (`verified_count == 0`), and (4) `bind_axiom_report_to_lean_sources` (`scan_lean_declarations` cross-checked against `AxiomCensusReport`).
- **`omega_certifiers`** (13 crate files + 5 `tests/omega_certifiers/` files):
  - `mathematical_claim.rs`: Static `MASTER_TRACEABILITY_REGISTRY` catalog (author record only; `AuthorityEffect: None`; does not replay Lean or open ledgers).
  - `phi1_certifier.rs`: Exact `BigRational` LP max-form verifier matching `PaperER007.lp_max_form_weak_duality`, explicitly tagged `LEAN_SOURCE_BINDING_STATUS = "SOURCE_BINDING_ONLY_NOT_NATIVE_LEAN_REPLAY"` with pinned SHA-256 hashes of `.lean` files and `ALLOWED_LEAN_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]`.
- **`omega_terminalizers`** (3 crate files + 1 `tests/omega_terminalizers/` file):
  - `pointed_classifier.rs`: Minimal 203-line FOC-T3 classifier partitioning `(phi, gamma)` into `ExactRepair` `(0, 0)`, `StabilizedSurvivor` `(>0, 0)`, `OpenObstruction` `(>0, >0)`, and rejecting `(0, >0)` with `TerminalizerRefusal::InconsistentWitness`, plus checked additive mass composition (`add_obstructions`).

### 3.5 State, Pipelines, Engines & LGGR (`omega_state`, `omega_pipelines`, `omega_engines`, `omega_local_green_global_red_lggr`)

- **`omega_state`** (24 crate files + 108 `tests/omega_state/` files incl. CAS blobs in `fixtures/upstream_history/`):
  - `task_admission.rs`: Compiles and validates bounded `S03-001` mixed-carrier packets against pinned frozen Git hashes (`S03_001_FROZEN_BASE`), performing zero file I/O or gate activation.
  - `sprint_governance.rs` & `coda_gtla_protocol.rs`: Compiles 6 `ProcessProfileKindV1` profiles across 9 `ProfileOperationV1` operations into the ordered 12-stage `CodaGtlaStage` sequence (`Carrier` -> `PriorWorkLedger`) and validates DAG dependencies, leases, and retrospectives.
- **`omega_pipelines`** (11 crate files + 6 `tests/omega_pipelines/` files):
  - `coda_gtla.rs`: Implements the 5-stage Master Normal Form evaluator across disjoint `T_auth`, `T_res`, `F_term` outcomes and enforces CODA_GTLA-T9 (an unlicensed `phi1 == 0` routes to `Outcome::Refused`, ignoring caller `license_granted` booleans without a witness).
  - `coda_gtlanf.rs`: Trait `Normalize` and marker wrapper `CodaGtlaNf<P>` (`normalize_l`, `include_i`, `t`), explicitly scoped as caller-supplied idempotence/determinism (verified only on the frozen nine-cell `Tags` fixture) with zero authority escalation.
  - `kleisli.rs`: `compose_k` / `then` over `omega_types::Refusable`, short-circuiting on refusal.
  - `rewrite_scheduler.rs`: Validates non-identity rewrites over `omega_wdp::coda::coda_gtla::evaluate_exact`, requiring invariant carrier manifests, componentwise non-increasing `(Phi1, Gamma2)`, strict descent in at least one coordinate, and fresh packet/replay hashes.
- **`omega_engines`** (41 crate files + 8 `tests/omega_engines/` files):
  - `licensed_commit.rs` — `[MAIN_ea049b0a]` vs `[LOCAL_WIP]`: Updates `ReportState` (`report_hash`, `step_count`) authorized by `ActionLicense`. In `[LOCAL_WIP]`, `commit` adds `keys: &omega_policy::EvaluatorKeyStore` and refuses execution unless `keys.evidence_holds(license)` (`Err("REPORT_LICENSE_EVIDENCE")`).
  - `obstruction_runtime.rs`: Explicitly scoped as an `f64` candidate-search runtime (`FLOAT_PHI_TOLERANCE_IS_NOT_AUTHORITY`); `ObstructionVerdict::Accept` marks eligibility for exact replay in `omega_wdp::coda::coda_gtla` rather than authority.
  - `quantum/prompt_density.rs`: Computes ordered-SHA-256 rank-<=16 (`MAX_COMPONENTS = 16`, entropy <= 4 bits) `f64` density matrices over `MIN_DIM = 28`..`MAX_DIM = 1024`, documenting single-state/global-sign blindness and non-reconstruction limitations.
  - Dead/parked artifact: `omega_engine/crates_rs/omega_engines/src/prompt_intake_engine.rs.parked` remains on disk (`Cargo.toml` documents removing a cyclic dependency).
- **`omega_local_green_global_red_lggr`** (Cargo package name `omega_epk`; 29 crate files + 10 `tests/omega_local_green_global_red_lggr/` files):
  - `lggr_engine.rs`: Exact rational LGGR I–III path composition with formal exponent terms `FormalExponent` (`c * e^{-beta A}`) represented symbolically over `Q` with zero floats and zero `exp` evaluation, plus gluing defect $\Delta_E \in \{-1, 0, 1\}$.
  - `lggr_v.rs`: Exact `BigRational` Bareiss/RREF rank soundness check $\text{rank}(Q \cdot D) = \text{rank}(D)$ using `linear_algebra` (`BasicMatrix`, `ExactRowReduction`), emitting an unsoundness witness $v \in \ker(Q \cdot D) \setminus \ker(D)$ when $\text{rank}(Q \cdot D) < \text{rank}(D)$, bounded by `MAX_LGGR_CELLS = 4096`.
  - `lggr_vi.rs`: Postprocessing rank monotonicity ($\text{rank}(F \cdot Q) \le \text{rank}(Q)$), Gram radical match ($\text{rank}(Q^T Q) = \text{rank}(Q)$), and separating query recovery ($\ker(FQ) \subseteq \ker(H)$) from full state recovery ($\text{rank}(FQ) = n$).
  - `adequacy.rs` (3,170 lines): Structural and numerical classification of detector capacity (`Undeclared`, `StructuralInadequate`, `NumericalCounterevidence`, `NumericallySupported`, `NumericalUnresolved`), refusing non-finite `f64` values via `float_to_rational` before comparison and holding no `Adequate` terminal (`BSC-CERT` remains open).

### 3.6 HCT, Search, Language Census & Chemistry (`omega_higher_category_theory`, `omega_search`, `omega_language_census`, `omega_chemistry`)

- **`omega_higher_category_theory`** (20 crate files + 19 `tests/omega_higher_category_theory/` files):
  - `coherence.rs` & `exchange.rs`: Executable finite checks for bicategory pentagon/triangle diagrams (`check_pentagon_coherence`) and middle-four interchange (`ExchangeQuadruple` on `TwoCategory`).
  - `operadic_nerve.rs`: Coloured multicategories (`ColouredOperad`) mapped to simplicial sets under `OperationLimits` (`reserve_exact`), constructive inner horn filler `fill_inner_horn_2_1`, zero floats, deterministic SHA-256 hashing.
- **`omega_search`** (27 crate files + 1 `tests/omega_search/` file):
  - `search_kernel.rs`: Content-addressed `SearchTraceStep` (`AuthorityEffect: EvidenceOnly`, SHA-256 `step_hash`) and `SearchKernel` trait.
  - `operators_phi_descent_beam_search.rs`: Rayon-parallel beam-pruned `PhiDescentBeamSearch` over `f64` `PhiDescentCandidate` (`estimate_delta_phi`, `apply`, `recompute_phi_exact`, `rollback`).
  - `beam.rs`: Contains `pub fn beam_search() {}` (empty) and `apply_omega_action` returning `Err("mocked".into())` alongside a later `select_nonincreasing` / `BeamError` witness block.
- **`omega_language_census`** (6 crate files, no `tests/omega_language_census/` dir):
  - CLI & library tracking live Rust vs live Python lines via `git ls-files -z -- *.py *.rs` against `omega_engine_operations/use_cases/cicd/language_census_manifest.json`, enforcing the shrink-only Python budget and 4:1 target.
- **`omega_chemistry`** (54 crate files + 1 `tests/omega_chemistry/` file `scaffold_not_certified.rs`):
  - Marked non-certified scaffold in `tests/omega_chemistry/scaffold_not_certified.rs`, yet `src/lib.rs` exports `pub mod ion_filter;`.
  - `src/ion_filter.rs` implements the KcsA 160-point 3D grid and `Omega` (`f64`) frontier search, and `src/ion_filter_cli.rs` defines `fn main()` without a corresponding `[[bin]]` entry in `omega_chemistry/Cargo.toml`.

### 3.7 WDP, Quantum & MUB (`omega_wdp`, `omega_wdp_action_host`, `omega_quantum_physics`, `omega_mub`)

- **`omega_wdp`** (238 crate files + 310 `tests/omega_wdp/` files) & **`omega_wdp_action_host`** (2 files):
  - Largest subsystem in `crates_rs`, housing the 9-layer CODA stack (`coda::coda_gtla::evaluate_exact`), 19L57G1 Genesis/Pre-Genesis bridges, finite observation/history/cost/guard kernels, DDC parser/move networks, institutional/IC kernels, and `wf_research` host bindings.
  - `omega_wdp_action_host` (`src/main.rs`, 55 lines) exposes a minimal JSON stdin/stdout action runner wrapping `omega_wdp`.
- **`omega_quantum_physics`** (203 crate files + 109 `tests/omega_quantum_physics/` files):
  - Finite-dimensional quantum mechanics substrate: density states, CPTP channels/instruments, Born pairing, stabilizer groups, Bell/CHSH/Cabello/Mermin-Peres contextuality, rational phase/holonomy, and Dirac/Jordan/Lie/representation modules, keeping exact `BigRational`/cyclotomic lanes distinct from numerical `f64` lanes.
- **`omega_mub`** (165 crate files + 289 `tests/omega_mub/` files/artifacts):
  - Dedicated d=6 mutually unbiased bases (MUB6) verification suite: Karlsson, Haagerup, Tao, Szollosi, and Weyl-Heisenberg covers, degree-2/4/6/8 SDP moment verifiers, continuous-manifold collar/residue covers, firewall/backdoor tests, plus `src/python.rs` (`pyo3` `cdylib` bindings).

### 3.8 Transitive Foundation & Remaining In-Scope Domain Crates (20 Crates)

- **Foundational Scalar/Type/Linear/Algebraic Crates (`constants`, `omega_kernel`, `omega_types`, `omega_linear_algebra` [`linear_algebra`], `omega_number_theory`, `omega_combinatorics`, `omega_finite_probability`, `omega_measurement`):**
  - Provide checked integer/rational/cyclotomic arithmetic, interval enclosures, domain-separated SHA-256/BLAKE3/JCS digests, `ExactDomain`, `BasicMatrix<T>` over generic `Semiring`/`Ring`/`Field`/`ExactRing`, Smith normal form, exact LDLT/Pfaffian, prime-log entropies (`LogForm`), Markov chains, and dimensional ratio checks (`QuantityRatio`). `omega_number_theory` and `omega_linear_algebra` own shared exact scalars and elimination so higher crates (`omega_finite_probability`, `omega_fusion_categories`, `omega_lie_theory`, `omega_quantum_physics`, `omega_mub`) do not duplicate them.
- **Homology, Holonomy, Sheaf, Functional, Lifts, Category, HoTT & Solvers (`omega_homology`, `omega_holonomy`, `omega_sheaf_theory`, `omega_functional`, `omega_lifts`, `omega_category_theory`, `omega_homotopy_type_theory`, `omega_solvers`):**
  - `omega_functional` owns `Phi1Functional`..`Phi4Functional`, `Gamma2Functional`, `XiFunctional`, and `MubFeasibilityWallFunctional` evaluation; `omega_solvers` proposes primal/dual witnesses (`solver_cohomology_simplicial_l1`, exact simplex, Farkas, Hodge rational decomposition, SAT/UNSAT core, Mayer-Vietoris) without licensing actions; `omega_homology`, `omega_holonomy`, and `omega_sheaf_theory` compute exact chain/cochain complexes, curvature commutators/connection Laplacians, and Cech `H^0`/`H^1` gluing obstructions (`omega_homology/src/lib.rs` explicitly marks TDA modules as best-effort shells unless marked otherwise); `omega_lifts` models adjunctive lift/descent licenses; `omega_category_theory` and `omega_homotopy_type_theory` supply finite categorical/type-theoretic structure records.
- **Domain Exact Physics & Fusion/Lie Crates (`omega_fusion_categories`, `omega_lie_theory`, `omega_general_relativity`, `omega_majorana`):**
  - `omega_fusion_categories` and `omega_lie_theory` compute exact pentagon/hexagon/Verlinde/Yang-Baxter data and exact finite-group/SU(2)/SO(3)/Lorentz/Clifford/Heisenberg/Weyl-Heisenberg structures over number fields from `omega_number_theory`. `omega_general_relativity` implements exact rational 4D Regge (`exact_regge`) alongside `f64`/scaffolded GR modules. `omega_majorana` (`#![forbid(unsafe_code)]`) implements GF(2) Majorana parity diagnostic playgrounds explicitly fenced with `AuthorityEffect: None`.

---

## 4. Observed Smells, Duplication, Drift & Open Residuals

### 4.1 Systemic Cross-Crate Code Patterns & Dead Code

1. **Injected `BoundaryRecord<hex8>` / `BoundaryError_<hex8>` / `CheckedInvariantExt_<hex8>` Boilerplate:**
   - Across **38 of the 44 M4 crates** (plus `omega_woland` in M3), modules contain `BoundaryRecord<hex8>` / `BoundaryError_<hex8>` stubs, `CheckedInvariantExt_<hex8>` panic-on-`None`/`Err` helpers (`unreachable!(...)`), or appended per-module mini-witness structs (`ThreeRoleCensus`, `FunctionalSumWitness`, `CanonicalRationalError`, `IntegerMatrix2x2Adjugate`, `TriangleCechSquare`, `FareyEdge`, `ZeroPadLift`, `PathConcatWitness`, `QuantityRatio`, `FiniteMassWitness`, `EnumerationBudget`, `SimplexEdgeCount`, `FusionChannelWitness`, `So2Carrier`, `ReindexBijection`, `ClosedDisplacement`, `BeamError`) stamped `// Claim: urn:omega:crates_rs:...:l4-production-boundary:v1` and `// Mutation Accounting: killed=6, survived=0...`: **35** M4 crates carry `BoundaryRecord<hex8>`, while **3** (`constants`, `omega_state`, and `omega_terminalizers`) carry `BoundaryError_` / `CheckedInvariantExt_` / `l4-production-boundary` markers without `BoundaryRecord<hex8>`.
   - **6** M4 crates carry none of these markers at all: `pfp_operads`, `pfp_immune`, `omega_language_census`, `omega_operad_canon`, `omega_wdp_action_host`, and `omega_prompt_workbench`. Most of these appended witnesses are exercised only by their co-located `#[cfg(test)]` modules and have no production callers.
2. **Quadruple Epistemic Immune Logic Split:**
   - Independent immune screening/consensus implementations exist in four places: (a) `omega_epistemic_immune_system` (`thymus`, `danger_gate`, `allostery`, `regulation`, `pfp_turn_loop`), (b) `pfp_immune` CLI (adds `BigRational` `decide` and causal `taint`/`exclusion`), (c) `omega_prompt_civilization/src/immune/` (8-module kernel U16), and (d) `pfp_operads/src/families/immune.rs` (348-line standalone screen/decide/branch-and-bound support). Changes to Hill thresholds, independent-set bounds, or lineage edge rules do not propagate automatically across `pfp_operads` and `omega_epistemic_immune_system`.
3. **Operad 4-Crate Split & Unwired Python Seam:**
   - `omega_operad_canon` (SSOT vocabularies), `omega_operad_theory` (5-tier theory + `kernel/` parity + optional `pyo3` module `omega_operad_theory_rs`), `omega_operads` (workflow quotient + `skill_garden` + `operad_runtime` + `immune_guards`), and `pfp_operads` (42 workflow families + standalone `pfp_operad` CLI) divide operad logic across four crates, while `omega_engine_pfp/ffi.py` routes exclusively through `RustSymbolGameHost` (`omega_symbol_game`) rather than `pfp_operad` or `omega_operad_theory_rs`.
4. **Package Aliasing, Stale Files & Unwired Binaries:**
   - Directory-to-package renames require care in Cargo filters: `omega_local_green_global_red_lggr` has `[package] name = "omega_epk"`, and `omega_linear_algebra` has `[package] name = "linear_algebra"`.
   - `omega_engine/crates_rs/omega_engines/src/prompt_intake_engine.rs.parked` is a dead file retained on disk after archive-cycle removal.
   - `omega_engine/crates_rs/omega_category_theory/Cargo.toml` warns that `src/mod.rs` is a stale dual entry (`[lib] path = "src/lib.rs"`); on disk this file is retired as `omega_engine/crates_rs/omega_category_theory/src/mod.rs.legacy`.
   - `omega_engine/crates_rs/omega_search/src/beam.rs` exports no-op `pub fn beam_search() {}` and stubbed `apply_omega_action` returning `Err("mocked".into())`.
   - `omega_engine/crates_rs/omega_chemistry/src/ion_filter_cli.rs` has no `[[bin]]` declaration in `omega_engine/crates_rs/omega_chemistry/Cargo.toml`, and `omega_chemistry` remains marked uncertified by `omega_engine/crates_rs/tests/omega_chemistry/scaffold_not_certified.rs`.

### 4.2 Local WIP Diffs (`[LOCAL_WIP]` vs `[MAIN_ea049b0a]`)

Seven M4 files (plus `omega_engine/crates_rs/Cargo.lock`) differ in the local `anomalon` checkout (`ac437050` + dirty tree, 11 commits behind `main` `ea049b0a`). Every `[LOCAL_WIP]` change closes unauthenticated trust-boundary gaps present in `[MAIN_ea049b0a]`:

| File (`omega_engine/crates_rs/...`) | `[MAIN_ea049b0a]` State | `[LOCAL_WIP]` Change | Remaining `OPEN_RESIDUAL` |
|---|---|---|---|
| `omega_contracts/src/authorization_basis.rs` | `SourceObservation::new` unauthenticated; `ConsistentAuthorizationCut::construct(t1, t2)` skips source-key MAC verification, transcript epoch bounds, and `modified_paths_digest`; `SingleUseStepPermit` is `Clone` with public fields. | Removes `SourceObservation::new`; adds `TrustStore::register_source_key` & `verify_source_attestation` (`omega.source-attestation.v1`); passes `&TrustStore` to `ConsistentAuthorizationCut::construct`; binds `candidate_sha`, `base_sha`, `sealed_commit_sha`, `modified_paths_digest` (`omega.modified-paths.v1`); makes `SingleUseStepPermit` private/non-`Clone` with `consume(self)`. | Signature change on `ConsistentAuthorizationCut::construct` requires updating downstream callers when rebased onto `main` `ea049b0a`. |
| `omega_policy/Cargo.toml` & `omega_policy/src/lib.rs` | `LicensingBoundary::mint(&proposal, &[])` accepts raw `TransitionProposal` without cryptographic evaluator attestation. | Adds `hmac = "0.12"` (`HmacSha256`), `EvaluatorKeyStore` (`register`, `certify`, `evidence_holds`), `CheckedPacket`, `LicensingError::UnauthenticatedEvidence`; `LicensingBoundary::mint(&self, keys: &EvaluatorKeyStore, packet: &CheckedPacket)` verifies HMAC `omega.evaluator-certificate.v1` + `Sha256(witness_artifact)` before `evaluate`. | Shared symmetric HMAC keys (`EvaluatorKeyStore`) bind evaluator-to-host trust within a single key store rather than asymmetric external PKI. |
| `omega_policy/src/custody_manifest.rs` | Does not reject undeclared regular files in `root_dir`, permits symlinks/unnormalized paths in `verify_indexed_entries_on_disk`, allows empty manifests, and checks `AxiomCensusReport` counts without matching Lean source declarations. | Adds `normalize_package_relative` + symlink refusal, `reject_undeclared_files` (`collect_regular_files`), empty-manifest refusal (`verified_count == 0`), and `bind_axiom_report_to_lean_sources` (`scan_lean_declarations` cross-check). | `scan_lean_declarations` is lexical source scanning, not full Lean kernel elaboration (`lake build` replay remains separate). |
| `omega_engines/src/licensed_commit.rs` | `commit(state, license, ...)` trusts `ActionLicense` without consulting `EvaluatorKeyStore`. | Adds `keys: &omega_policy::EvaluatorKeyStore` parameter and rejects commit if `!keys.evidence_holds(license)` (`REPORT_LICENSE_EVIDENCE`). | Requires callers on `main` `ea049b0a` to supply `EvaluatorKeyStore`. |
| `tests/omega_policy/licensing_boundary_holes.rs` & `tests/omega_policy/custody_manifest_falsification.rs` | Tests `LicensingBoundary::mint(&proposal, &[])` directly; lacks undeclared-file, empty-manifest, and Lean-source declaration mismatch regression tests. | Migrates tests to `EvaluatorKeyStore::certify` + `LicensingBoundary.mint(&keys, &packet)`; adds 4 adversarial custody falsification tests. | Must be merged together with the `omega_policy`, `omega_contracts`, and `omega_engines` `[LOCAL_WIP]` changes (local branch is 11 commits behind `ea049b0a`). |

In addition to the 7 modified M4 WIP files above, **5** non-conflicting M4 files were updated on `[MAIN_ea049b0a]` after `ac437050`, plus a direct `Cargo.lock` rebase conflict:

- `omega_engine/crates_rs/omega_epistemic_immune_system/Cargo.toml`: `main` `ea049b0a` pins `ed25519-dalek = "=3.0.0"` (vs `"2.2"` at `ac437050`).
- `omega_engine/crates_rs/omega_higher_category_theory/Cargo.toml`: `main` `ea049b0a` pins `proptest = "=1.12.0"` (vs `"1.5"` at `ac437050`).
- `omega_engine/crates_rs/omega_kernel/Cargo.toml`: `main` `ea049b0a` adds `ed25519-dalek = "=3.0.0"` to `[dependencies]` (beyond `[dev-dependencies]` at `ac437050`).
- `omega_engine/crates_rs/omega_solvers/Cargo.toml`: `main` `ea049b0a` pins `rand = "=0.10.2"` and `rand_distr = "=0.6.0"` (vs `"0.8"` / `"0.4"` at `ac437050`).
- `omega_engine/crates_rs/omega_wdp/src/primitives/census.rs`: `main` `ea049b0a` adds `std::path::Component::ParentDir` (`..`) path-traversal refusal.
- `omega_engine/crates_rs/Cargo.lock` (**rebase conflict**): `main` `ea049b0a` updated lockfile entries (e.g., lines `1784–1785` adjacent to `omega_policy`, `3,525` total lines) while `[LOCAL_WIP]` (`3,419` lines) adds `hmac = "0.12"` (`[[package]] name = "hmac"` around line `610` and `"hmac"` in `omega_policy`'s dependency list around line `1668`). Regenerating `Cargo.lock` against `ea049b0a` + `omega_policy`'s `hmac = "0.12"` is required on rebase.

### 4.3 Narrowest Defensible Summary & `OPEN_RESIDUAL` Register

- **What the inspected crates implement and check:** Deterministic, overflow-checked (`overflow-checks = true`), largely `BigRational`/`BigInt`/cyclotomic exact arithmetic across math/solver/immune/PCIV/operad/LGGR/WDP kernels; compile-time `omega.contract.v1` and council BCNF gates (`omega_contracts/build.rs`); `AuthorityEffect::None` firewalls and opaque host-capability separation (`certificate_promotion.rs`); two-signal and exact Hill consensus gates (`omega_epistemic_immune_system`); and isolated workspace-copy checks (`pfp_operads/src/workshop.rs`).
- **What remains `OPEN_RESIDUAL` or unverified by inspection alone:**
  1. **No test/build execution was performed in this review:** Compilation and test pass rates on `ea049b0a` vs merged `[LOCAL_WIP]` were not executed here (`OPEN_RESIDUAL` until `cargo test` runs on the target revision).
  2. **Lean Source Binding Only:** `omega_certifiers/src/phi1_certifier.rs` explicitly flags `SOURCE_BINDING_ONLY_NOT_NATIVE_LEAN_REPLAY`; Rust crates check SHA-256 hashes or lexical declarations (`[LOCAL_WIP]`), not live Lean kernel elaboration.
  3. **Diagnostic vs Exact Planes:** `omega_engines::obstruction_runtime` (`f64`), `omega_engines::quantum::prompt_density` (`f64`, rank <= 16), `omega_search::operators_phi_descent_beam_search` (`f64`), `omega_chemistry::ion_filter` (`f64`), and `omega_epk::adequacy` (`BSC-CERT` open; no `Adequate` verdict) are non-authoritative diagnostic search/classification planes requiring downstream exact replay (`omega_wdp::coda::coda_gtla`) before policy evaluation.
  4. **Merge/Divergence State:** `[LOCAL_WIP]` security fixes (`ac437050` + dirty tree) sit 11 commits behind `main` (`ea049b0a`) and modify public signatures in `ConsistentAuthorizationCut::construct`, `LicensingBoundary::mint`, and `licensed_commit::commit`.
  - **Narrowest defensible claim:** The 44 reviewed `crates_rs` crates separate exact rational/algebraic evidence generation, `f64` heuristic candidate search, immune screening, and policy/authorization firewalls in source structure, while cryptographic source/evaluator binding in `[LOCAL_WIP]` closes specific unauthenticated-packet bypasses present in `[MAIN_ea049b0a]` pending rebase and build/test execution.
  - **Next check needed:** Rebase/reconcile `[LOCAL_WIP]` onto `main` `ea049b0a` and run scoped `cargo test --offline -p omega_contracts -p omega_policy -p omega_engines -p pfp_operads -p omega_epistemic_immune_system -p omega_prompt_civilization` (plus workspace `omega_contracts` `build.rs` pilot/projection audits).

---
## 5. Explicit File Inventory Table

Every file below is verified present on disk under `omega_engine/crates_rs/` (`anomalon` `main` `ea049b0a` mirror), with `[LOCAL_WIP]` tagging the 7 M4 files modified in the local `anomalon` checkout (`ac437050` + dirty tree).

### 5.1 Core M4 Manifest Crates (20 Crates — 1,166 Crate Files + 973 Test Files)

#### `omega_engine/crates_rs/omega_contracts/` (106 crate files; 32 `tests/omega_contracts/` files)

- **Scope summary:** Build-time corpus/BCNF gate, authorization basis, three-role authority, host promotion firewall

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_contracts/build.rs` | Crate | Compile-time build gate / validator |
| `omega_engine/crates_rs/omega_contracts/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_contracts/evidence/ec16c_pilot_inject.sh` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/evidence/ec16c_pilot_injections.txt` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_contracts/evidence/EvidenceExport.lean` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/evidence/injections.md` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_contracts/evidence/obl04_correspondence.md` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_contracts/evidence/observation_cost_pilot.evidence_manifest.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_contracts/evidence/observation_cost_pilot.evidence_spec.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_contracts/src/artifact_policy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/audit_declarations.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/audit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/authorization_basis.rs` | Crate | Crate source module `[LOCAL_WIP]` |
| `omega_engine/crates_rs/omega_contracts/src/bin/attest_build.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_contracts/src/bin/evidence_gate.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_contracts/src/binding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/build_attestation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/certificate_promotion.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/contract_descriptors.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/contract_images.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/contract_property_witnesses.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/contracts_contract.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/corpus_ids.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/council_canon.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/council_decision_wire.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/council_standard_decision.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/descriptors_bindings.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/descriptors_laws.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/descriptors_product_spine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/descriptors.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/enforcement_artifacts.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/enforcement_generate_macros.py` | Crate | Parity fixture generator / helper script |
| `omega_engine/crates_rs/omega_contracts/src/enforcement_generated.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/enforcement_governance_blackrod.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/enforcement_governance_errors.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/enforcement_governance_woland.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/enforcement_governance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/enforcement_macros.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/enforcement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/evidence_manifest.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/file_contract_substring.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/functional_property_witnesses.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/improvement_canonical_json.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/improvement_ids.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/improvement_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/improvement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/in_code_contracts.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/kinds.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_contracts/src/mub_domain_ownership.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/no_authority.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/nomos_urn_golden_parity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/nomos_urn.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/normal_forms.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/omega_contract_binding_audit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/operator_gauge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/published_corpus.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/registry_math_corpus.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/registry_projections.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/registry_v1_loader.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/registry_v1_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/registry_v1_validate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/registry_v1_vocabulary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/registry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/runtime_subsystem.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/runtime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/schema.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/sealed.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/three_role_authority.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_analysis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_authority_laws.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_candidates.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_evidence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_execution.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_fixed_layer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_governance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_identity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_intake.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_operators.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_representation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits_structure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/traits.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validate_architecture.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_artifact.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_assertions.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_decision.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_file_audit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_generated.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_invariant_atlas.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_lean_obligations.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_registry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_rules.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_source_bindings.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_validator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation_violation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/validation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness_capability.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness_directive.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness_empirical.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness_evidence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness_law_checker.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness_property_macros.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness_totality_macros.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness_witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_contracts/src/witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_contracts/artifact_policy.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/authority_gates.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/binding_audit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/certificate_promotion_firewall.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/contract_projections.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/corpus_ids.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/council_canon.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/council_standard_decision_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/ddc_file_contract_gate.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/ddc_v1_12_subset_of_v1_13.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/evidence_gate.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/fixtures/epistemic_no_go/provenance_cases.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_contracts/fixtures/nomos_urn_golden_vectors_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_contracts/fixtures/python_council_standard_decision_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_contracts/functional_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/governance_math_corpus.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/governance_validator.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/invariant_atlas_schema_gate.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/math_contract_baseline.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_contracts/math_contract_gate.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/rust_file_contract_baseline.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_contracts/rust_file_contract_gate.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/source_binding_command.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/source_bindings.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/support/workspace_sources.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/v1_contract_firewalls.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/v1_core_layers.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/v1_corpus_gate.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/v1_fixtures.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/v1_image_descriptor_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/v1_math_recent.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_contracts/v1_rust_binding_conformance.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_policy/` (15 crate files; 10 `tests/omega_policy/` files)

- **Scope summary:** Exact Decimal admissibility/licensing boundary, HMAC EvaluatorKeyStore [LOCAL_WIP], custody manifest verifier

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_policy/Cargo.toml` | Crate | Crate manifest and dependencies `[LOCAL_WIP]` |
| `omega_engine/crates_rs/omega_policy/src/bin/omega_policy_manifest_gate.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_policy/src/bin/policy_gate_eval.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_policy/src/closure_regime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_policy/src/custody_manifest.rs` | Crate | Crate source module `[LOCAL_WIP]` |
| `omega_engine/crates_rs/omega_policy/src/evaluation_hierarchy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_policy/src/jcs.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_policy/src/lib.rs` | Crate | Crate library root and module exports `[LOCAL_WIP]` |
| `omega_engine/crates_rs/omega_policy/src/local_ci_gates.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_policy/src/pr_audit/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_policy/src/pr_audit/refute.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_policy/src/pr_audit/verify.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_policy/src/pr_audit/wire.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_policy/src/trichotomy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_policy/src/xi_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_policy/conformance_gamma2_trichotomy.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_policy/conformance_pl012_descent_dsl.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_policy/custody_manifest_falsification.rs` | Test/Fixture | Rust integration/parity test `[LOCAL_WIP]` |
| `omega_engine/crates_rs/tests/omega_policy/fixtures/conformance/08_gamma2_cochain_refusal.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_policy/fixtures/conformance/09_trichotomy.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_policy/fixtures/conformance/README.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_policy/fixtures/python_pr_audit_refute_verify_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_policy/licensing_boundary_holes.rs` | Test/Fixture | Rust integration/parity test `[LOCAL_WIP]` |
| `omega_engine/crates_rs/tests/omega_policy/local_ci_gate_eval.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_policy/pr_audit_python_parity.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_certifiers/` (13 crate files; 5 `tests/omega_certifiers/` files)

- **Scope summary:** Static MASTER_TRACEABILITY_REGISTRY, Phi1 LP max-form certifier & pinned Lean SHA-256 bindings

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_certifiers/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_certifiers/src/authority_minting.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/c005_decode_checks.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/certificate_boundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/checked_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/closure_certificate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/counterfeit_detection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_certifiers/src/mathematical_claim.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/meron_certificate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/meron_hamiltonian_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/operator_closure_certifier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_certifiers/src/phi1_certifier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_certifiers/fixtures/c005_decode_checks_golden.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_certifiers/negative_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_certifiers/paper_claim_traceability.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_certifiers/phi1_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_certifiers/phi1_form_lean_parity.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_terminalizers/` (3 crate files; 1 `tests/omega_terminalizers/` files)

- **Scope summary:** FOC-T3 pointed obstruction classifier (phi, gamma) & checked additive mass

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_terminalizers/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_terminalizers/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_terminalizers/src/pointed_classifier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_terminalizers/descent_integration.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_state/` (24 crate files; 108 `tests/omega_state/` files)

- **Scope summary:** S03-001 mixed-carrier task admission, sprint governance, 12-stage CODA/GTLA protocol, witness DAGs

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_state/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_state/src/application_convergence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda_corpus_migration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda_foundations_registry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda_gtla_protocol.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda_gtla_run_receipt.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda_gtla_t26_glue.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda1_classifier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda2_degree_shift.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda3_lift_license.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda4_transition_coverage.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda6_defect_terminalization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda7_migration_bundle.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/coda8_import_oracle_firewall.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/delta2_closure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_state/src/operator_registry_runtime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/published_series_agreement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/research_claim_binding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/research_program_common.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/software_change_profile.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/sprint_governance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/task_admission.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_state/src/witness_receipt_dag.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_state/application_convergence.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda_corpus_migration.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda_foundations_registry.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda_gtla_protocol.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda_gtla_run_receipt.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda_gtla_t26_glue.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda1_classifier.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda2_degree_shift.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda3_lift_license.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda4_transition_coverage.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda6_defect_terminalization.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda7_migration_bundle.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/coda8_import_oracle_firewall.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/delta2_closure.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/fixtures/.gitattributes` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/gtoc1_fixture_matrix_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/gtoc1_receipt_matrix_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/gtoc2_fixture_matrix_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/gtoc2_receipt_matrix_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/gtoc3_lift_license_fixture_matrix_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/gtoc3_lift_license_receipt_matrix_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/legacy_compile_context_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/legacy_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/operator_registry_fixture_matrix_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/operator_registry_receipt_matrix_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/protocol_receipts_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/protocol_trace_exact_repair_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/README.synthetic_program.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s03_001_task_admission_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s03_001_task_admission_receipt_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s03_002_gtoc7_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s03_002_gtoc7_receipt_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s03_002_gtoc7_verification_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s04_001_witness_tower_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s04_001_witness_tower_receipt_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_001_canonical_render_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_001_gtoc_gtla_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_001_gtoc_gtla_run_receipt_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_001_gtoc_gtla_verification_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_002_gtoc4_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_002_gtoc4_receipt_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_002_gtoc4_verification_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_003_gtoc6_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_003_gtoc6_receipt_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_003_gtoc6_verification_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_004_gtoc8_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_004_gtoc8_receipt_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/s06_004_gtoc8_verification_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/sprint_governance_packet_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/sprint_retrospective_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/synthetic_program_fixture_custody.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/0010e84287f8c1f7263480cd1dba1bcc533f7df6c9a6de08ace93dd3f547827a.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/0d3e2f92f5aec105cdb35daa8599785c1f8db8bc737af18dd77305f9b7a535a2.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/109b4f3626d194289807769a7937e5e2e8883475d8edf3561bc66924717e9119.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/1309f0b2ac0da28bab2196d34338a40fd254660fda30578f0f0649f5daac14ed.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/14436ce2aa9bc71049e52d159c36094398b694da29ad04f7626cc93b5ea22a09.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/264c90fde2814d9197d78258c2ccc948259c895b32f85b70ae64fd70cf48d879.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/2a54c355e52441b7b470a2cb075b565bc3f81ba1be857e42f09c23498f90a02f.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/2c0c13288a71260922cc5688f249a8351d9c40a21217797b4bf2d7669b87f9bf.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/2ecb0327f15664b74f1394aa15e63627818d878aa16e1cddc6e90d900b6b075f.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/35d54528f8bf54f6a3e93b4957b412fc22f9a19139c13332be97d11b77252439.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/3d261e061ab7988891c7ecbb9b762b3d3146d7b961b14231fd6dd88245161679.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/4154eb156a3eb0960fdd227e18073d799b87657d65ec4b41756f3e94f24c5479.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/4a7d644eda9eea04292e78d60409fd880cc2825fcc0b4dddc7be760e800f1af8.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/4bbdc1a419430676f97ce129b29adf0e2ba4c1cb352362fdd5423d3e9cc34d65.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/4d6d55baf039a57d5ad855a553f5f1437a44ed8732a63cd8a7d628872d279dd1.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/50edc0fcc457a138692d01fd212562ccce6bd0916f731cb36024c433e697ba1b.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/53b9e7d880aa1f52c6d847a28cdabb785be09f94e426b2bde3344ab9eee47a8c.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/56fb66000f87a56bac7a821d75014a4f9439c465ea7e748e2f93abb7ff1517af.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/605c842bef97041cdb111c6e167259ab0483084361c1ddc6cf20fb1711b60d01.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/69c9ca1e2863bb7ba56b3d2b4d819127cad06b2d827c4ee47bece57a05dab3c8.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/7b89875eeee19814ab4da48c182c0bb4f5837e87c6801e2d9758af9815bef9a4.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/8904c36f0dce155de2c735d1199b553f2a4b5772121d462318515a449938d951.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/9385659a53e2130e7c30c5bf4cde476b58dd84225db991632d5a358961ae2a52.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/9396b64dbd13a13f0def9fe111c0f2a25c4627642ad6f98d0d179d285f107d40.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/a4e2e54ea5e594c65089ee8fe04e17cab61e3e5a2b34990c529889185e7e535a.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/a991591a7f02a859de05f4131b83ae7faba4fc0401da748be8b88910a9399768.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/ac2c0f1f10c90f7486c22317ee5541595014fdbdad63cb1c3adfe584852eec65.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/b809437dd2ce3d0d2402da8804ded8ba94ef9f6010cc74721ee2e28b99551950.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/b840689495f500791b4f619a47d8c22fe4fd0de4ddf97ac84df1af122b67168a.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/bbfd2169a45bcb6cb83bcd81ae3ffab56b8b449ca46463bd1a4a768e37820407.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/c167ed6e93d53f12aa5834a01a069a19843fa2df72b9c75147715c10fecf47c1.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/c2eabc9f7afa4ae15f4d04fd2702f0772b4ee92f45a335f6dfb962ffbb4b0617.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/c99b54582a34bda0b98405f78370f3e5ec4e8e3da68dfafe1a6c6bcb010794bf.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/cc089b4ad71ef84c75c79a7d5cac8a810e0ea278aba4aaadec252880dcc8eb73.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/d0deb4b52f734e54016409c7fa7f35cc5265a78d354aa0c745997ce2eae17a8c.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/d5cd968aaa83386da6bf2db2b45cd8939d32f63410d309a926c3f52615145c56.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/da57f9f89dd396cbd1bca72880d024c81a4d3238bd6f78af9add06572c3f160f.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/dd89947a4b5fc6b20aadaa66c58fcf567a0c5ade083638abf924ccd9cf4ad372.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/de753b8664cd118f83f18399161c33887316f4e93702ff34f39ace8b9bcb46af.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/e08238f971301bb12a98dfea5f80ea51fd8650ef4670a664d1fa5e22035ee3e4.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/e09fb35859f3905368df27e0121c05c9a590f7a82bd3f710c0cc0c74a5d5a639.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/ecce0b7b1a8bd8565c717fa93e969c8434f63c4c4bb3bcea0f65546336956b48.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/f0625ddbfa5aec2142ddab2ed0c3f2f94f56097d2d95b1f5b67fa47fc6490954.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/fc761eb0c248ad03d7b79c72aa0b3fd1a82a4b46b9f3a956dccfe2de029362bd.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/blobs/fda813dbe86f6aa841fd2bc0a25ddb6c868ec8a9af438fdf83519fe5e37bb9dd.blob` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/custody.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/fixtures/upstream_history/README.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_state/operator_registry_runtime.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/published_series_agreement.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/research_claim_binding.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/software_change_profile.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/sprint_governance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/support/synthetic_program_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/support/upstream_history.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/task_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/upstream_fixture_custody.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_state/witness_receipt_dag.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_pipelines/` (11 crate files; 6 `tests/omega_pipelines/` files)

- **Scope summary:** 5-stage CODA_GTLA MNF evaluator, T9 non-promotion firewall, CODA_GTLANF L/I/T, Kleisli, exact rewrite scheduler

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_pipelines/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_pipelines/src/bounded_rewrite.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_pipelines/src/coda_gtla.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_pipelines/src/coda_gtlanf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_pipelines/src/finite_lambda_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_pipelines/src/kleisli.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_pipelines/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_pipelines/src/loop_step.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_pipelines/src/report_route.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_pipelines/src/rewrite_scheduler.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_pipelines/src/runtime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_pipelines/coda_gtlanf_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_pipelines/exact_rewrite_scheduler.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_pipelines/finite_lambda_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_pipelines/fixtures/gtlanf_parity_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_pipelines/loop_step_terminalize.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_pipelines/omega_runtime.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_engines/` (41 crate files; 8 `tests/omega_engines/` files)

- **Scope summary:** Licensed commit [LOCAL_WIP], f64 candidate-search obstruction runtime, SHA-256 prompt density, accounted search

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_engines/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_engines/src/cycle_aware.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/engine_invariants.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/engine_stream.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/everett.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/examples/benchmarks.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/examples/replays.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/examples/replays/cases.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_engines/src/licensed_commit.rs` | Crate | Crate source module `[LOCAL_WIP]` |
| `omega_engine/crates_rs/omega_engines/src/multipath_iterator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/obstruction_branch_search.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/obstruction_metrics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/obstruction_runtime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/operator_algebra_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/prompt_intake_engine.rs.parked` | Crate | Parked dead file (excluded from compilation) |
| `omega_engine/crates_rs/omega_engines/src/quantum/complex_quantum_density_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/cycle_space_projector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/dda_orbit_state_solver.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/density_config.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/density_diagnostics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/density_error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/density_from_h1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/density_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/density.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/entropy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/eqcm_deliberation_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/gomc_diagnostics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/graph_density.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/harmonic_density.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_engines/src/quantum/packed_density_operator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/process_matrix_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/prompt_density.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/quantum_channel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/quantum_density_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/quantum_geometry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/quantum_information_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/reasoning_density.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/residual_density_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_engines/src/quantum/semantic_geometry_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_engines/multipath_iterator.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_engines/prompt_density.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_engines/semantic_geometry_1024_test.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_engines/su2_holonomy_multipath.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_engines/test_dda_orbit_state_solver.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_engines/test_eqcm_deliberation_engine.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_engines/test_reasoning_density_full.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_engines/test_uhlmann_fidelity_integration.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_local_green_global_red_lggr/` (29 crate files; 10 `tests/omega_local_green_global_red_lggr/` files)

- **Scope summary:** Cargo pkg `omega_epk`: exact rational formal exponents, LGGR V rank soundness, LGGR VI Gram probing, detector adequacy

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/adequacy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/bound_measurement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/descent.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/finite_cases.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/finite_geometry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/history.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/ledger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_iv.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_overlay.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_v.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lggr_vi.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/linear.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/matrix_path_kernel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/prime_seam.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/record.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/recurrence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/registry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/signature.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/residual_families/wire.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/streaming.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/verdict.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/verified_continuation_context_v2_refusal_store.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/verified_continuation_context_v2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_local_green_global_red_lggr/src/witnesses.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/canary_no_raw_payload.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/cross_instance_stability.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/lggr_prime_seam.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/lggr_v_allocation_budget.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/recurrence_accounting.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/residual_family_wiring.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/round_trip_gamma2_zero.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/terminalize_row_seal.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/v2_field_isolation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_local_green_global_red_lggr/wire_phi1_gamma2.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_operad_canon/` (9 crate files; 0 `tests/omega_operad_canon/` files)

- **Scope summary:** SSOT operad vocabularies (`OPERAD_TYPES`, `OPERAD_COLOURS`) and `DdcOp` re-export

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_operad_canon/canon/operad_canon.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_operad_canon/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_operad_canon/src/bin/operad_canon.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_operad_canon/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_operad_canon/src/render.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_canon/src/subcolour.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_canon/src/types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_canon/tests/canon.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/omega_operad_canon/tests/wire_reader.rs` | Crate | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_operad_theory/` (37 crate files; 9 `tests/omega_operad_theory/` files)

- **Scope summary:** 5-tier mathematical operads, byte-compatible `kernel/`, optional PyO3 `#[pymodule]` `omega_operad_theory_rs` (no `cdylib` in `Cargo.toml`)

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_operad_theory/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_operad_theory/src/applications/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_operad_theory/src/applications/oeas_workflow_operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/catalog/operad_colours.v1.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_operad_theory/src/deformation/bar_cobar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/deformation/cooperad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/deformation/koszul_duality.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/deformation/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_operad_theory/src/deformation/quadratic_operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/foundation/colored_operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/foundation/colour_catalog.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/foundation/colour.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/foundation/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_operad_theory/src/foundation/monoidal_operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/foundation/operation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/foundation/planar_tree.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/foundation/span_operand.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/geometric/en_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/geometric/little_disks.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/geometric/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/canonical.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/capability.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/cells.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/model.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/obligations.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/reindex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/result.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/terms.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/kernel/trace.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_operad_theory/src/python.rs` | Crate | PyO3 `#[pymodule] omega_operad_theory_rs` binding module |
| `omega_engine/crates_rs/omega_operad_theory/src/realization/algebra_over_operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/realization/associativity_witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operad_theory/src/realization/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_operad_theory/src/realization/module_over_operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_operad_theory/canonical_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operad_theory/colour_catalog_pins.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operad_theory/fixtures/canonical_parity.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operad_theory/fixtures/ddc_golden_cases.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operad_theory/generate_canonical_parity.py` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operad_theory/generate_ddc_parity.py` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operad_theory/kernel_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operad_theory/operad_term_unit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operad_theory/operad_theory_tests.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_operads/` (15 crate files; 20 `tests/omega_operads/` files)

- **Scope summary:** Workflow quotienting, `skill_garden` archival policy, `operad_runtime`, port-based `immune_guards`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_operads/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_operads/src/compose.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/estate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/graph.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/immune_guards.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/immune_ports.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_operads/src/op_inventory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/operad_runtime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/planar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/policy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/skill_garden.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/skill_listing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/workflow_quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_operads/src/workflow.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_operads/compose_goldens.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/estate_composition_contract.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/estate_lifecycle_contract.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/fixtures/compose_goldens.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operads/fixtures/op_inventory_goldens.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operads/fixtures/python_danger_policy_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operads/fixtures/python_immune_guards_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operads/fixtures/python_planar_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operads/fixtures/python_workflow_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operads/fixtures/skill_garden_cull.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operads/fixtures/workflow_graph.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_operads/immune_guards_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/op_inventory_goldens.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/planar_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/policy_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/skill_garden_cull.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/workflow_graph.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/workflow_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/workflow_quotient.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_operads/workflow_step_contract.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/pfp_operads/` (171 crate files; 0 `tests/pfp_operads/` files)

- **Scope summary:** Standalone CLI `pfp_operad`, 42 workflow families (`wf06`–`wf49`), `Guard`, `Ledger`, CREIMT `repair`, `Workshop`, `families/immune`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/pfp_operads/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/pfp_operads/examples/check.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/envelope.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/failure.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/family_judge.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/family_next.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/grounding.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/judge.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/laws.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/ledger_after_first_run.jsonl` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/examples/load.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/loaded.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/mining.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/repair/request.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/repair/source/answer.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/repair/source/control.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/run.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/trial.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/witness_turn.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/examples/witness.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/README.md` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/pfp_operads/src/bin/pfp_operad.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/pfp_operads/src/datum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/envelope.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/exact.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/attempts.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/cochain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/domains.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/duality.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/fence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/immune.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/labelled.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/layer4.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/layer5.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/layer678.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/monic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/pattern.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/reading.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/sealed.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf06.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf07.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf08.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf09.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf10.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf11.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf12.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf13.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf14.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf15.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf16.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf17.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf18.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf20.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf21.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf22.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf23.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf24.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf25.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf26.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf27.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf28.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf29.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf30.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf31.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf32.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf33.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf34.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf35.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf36.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf37.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf38.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf39.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf40.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf42.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf43.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf44.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf45.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf46.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf47.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf48.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/wf49.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/families/xor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/graph.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/grounding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/host.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/judge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/laws.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/learning.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/ledger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/pfp_operads/src/loading.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/mining.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/patch.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/perm.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/remaining_claim_closure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/repair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/running.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/term.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/turns.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/src/workshop.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/pfp_operads/tests/attempts.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/cochain.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/datum.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/domains.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/duality.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/envelope.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/exact.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/families.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/fence.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/graph.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/grounding.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/host.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/immune.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/judge.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/labelled.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/laws.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/layer4.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/layer5.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/layers678.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/learning.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/ledger.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/loading.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/mining.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/monic.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/patch.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/pattern.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/perm.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/repair.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/running.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/sealed.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/turns.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf06.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf07.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf08.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf09.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf10.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf11.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf12.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf13.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf14.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf16.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf17.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf18.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf20.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf21.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf23.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf24.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf25.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf26.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf27.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf29.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf30.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf31.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf32.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf33.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf35.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf36.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf38.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf39.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf40.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf42.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf43.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf44.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf45.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf46.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf47.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wf48.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/wire_reader.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/workshop.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_operads/tests/xor.rs` | Crate | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_epistemic_immune_system/` (24 crate files; 24 `tests/omega_epistemic_immune_system/` files)

- **Scope summary:** EIS 4-gate protocol (`ThymusGate`, `TwoSignalDangerGate`, exact `AllostericConsensusGate`, `TregSupervisor`, DSSE registry)

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_epistemic_immune_system/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/activation_ports.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/activation_use_case.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/activation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/admission.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/allostery.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/anti_skill.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/authenticated.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/authorization_envelope.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/bin/sign_capability_registry.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/capability_registry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/clonal_selection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/danger_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/formulary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/host_checks.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/host_health.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/independence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/normalization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/pfp_turn_loop.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/pharmacy_search.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/regulation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/signal_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_epistemic_immune_system/src/thymus.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/activation_independence_witness.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/activation_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/activation_use_case_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/admission_support.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/authenticated_custody.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/authorization_envelope.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/capability_registry.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/fixtures/admission_support.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/fixtures/pfp_immune_turn_loop_golden.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/fixtures/python_activation_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/fixtures/python_guard_use_case_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/fixtures/python_host_checks_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/fixtures/python_independence_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/fixtures/python_signal_gate_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/host_checks_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/independence_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/learning_regulation_composition.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/legacy_state_fences.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/normalization_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/pharmacy_search.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/registry_signing_cli.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/regulation_exact_boundaries.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/signal_gate_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_epistemic_immune_system/support_falsifiers_parity.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/pfp_immune/` (5 crate files; 0 `tests/pfp_immune/` files)

- **Scope summary:** Standalone CLI `pfp_immune` (`screen`, `decide`, `taint`, `select`, `exclusion`) over EIS + PCIV

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/pfp_immune/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/pfp_immune/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/pfp_immune/src/main.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/pfp_immune/tests/parity_tests.rs` | Crate | Rust integration/parity test |
| `omega_engine/crates_rs/pfp_immune/tests/wire_reader.rs` | Crate | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_prompt_civilization/` (33 crate files; 18 `tests/omega_prompt_civilization/` files)

- **Scope summary:** Immutable `PromptGenomeV1`, `PromptFitnessV1`, exact PageRank, Lamarckian receipt, 12-class pharmacy, genealogy, forge, `immune/`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_prompt_civilization/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_prompt_civilization/src/antimorphism.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/civilization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/convergence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/crossover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/domain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/ecology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/evidence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/fitness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/forge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/genealogy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/allostery.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/clonal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/complement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/danger_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/mhc.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/proofreading.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/thymus.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immune/treg.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/immunity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/lamarckian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/learning_signals.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_prompt_civilization/src/matching.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/metabolism.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/pharmacy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/prompt_family_v2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/prompt_family.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/rank_port.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/rank.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/record.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_civilization/src/society.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/adversarial_authority_fuzz.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/allosteric_quorum.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/antimorphism_detectors.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/fixtures/learning_signals.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/fixtures/metabolism.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/fixtures/python_pharmacy_overlap_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/fixtures/python_prompt_family_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/fixtures/rank_port.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/learning_signals.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/metabolism.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/oeeis_kernel.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/pharmacy_overlap.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/pharmacy_raw_binding_contract.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/prompt_ecology.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/prompt_family_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/prompt_node_v2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/rank_port.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_civilization/rational_solvers_falsification.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_prompt_workbench/` (22 crate files; 14 `tests/omega_prompt_workbench/` files)

- **Scope summary:** Clause-slot homology/GF(2) frustration, ordered byte-feature density (`R1`–`R5b`), 24 `SELF_AUTHORITY_KEYS` refusal

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_prompt_workbench/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_prompt_workbench/src/apply.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/bin/ab_workbench.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_prompt_workbench/src/bin/record_demo.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_prompt_workbench/src/catalog/procurement_response.schema.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_prompt_workbench/src/catalog/workbench_ops.v1.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_prompt_workbench/src/check.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/extract.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_prompt_workbench/src/ops.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/package.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/prepare.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/prompts.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/quantum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/receipt.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/restart.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/revision.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/tiered.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/topology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/trajectory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/util.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_prompt_workbench/src/zip.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/challenger_m1_stress.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/common/mod.rs` | Test/Fixture | Submodule index |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/extraction_fallback.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/fixtures/sample_operads.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/fixtures/sample_seed.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/fixtures/supplier_operads.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/fixtures/v5_supplier_user_prompt.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/formatting.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/revision.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/tiered.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/topology.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/trajectory.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/uncertainty_contract.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_prompt_workbench/workbench.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_wdp/` (238 crate files; 310 `tests/omega_wdp/` files)

- **Scope summary:** Witnessed Difference Programme: 9-layer CODA stack, `coda_gtla::evaluate_exact`, 19L57G1 Genesis bridges, DDC/IC kernels

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_wdp/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_wdp/src/action_observation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/amplitude_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/application_kernel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/authority_gap.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/bin/genesis_extension.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/bin/obl04_correspondence.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/bin/omega_coda_cli.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/bin/omega_dda_gate.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/bin/omega_ddc_parse.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/bin/omega_operad_mcp.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/bin/wdp_guarded_history.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/bin/wdp_guarded_search.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/bridges.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/calibrated_reports.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/calibration_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/carrier_binding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/clock_adequacy_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/cochains.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/coda_gtla.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/diagnostic_routing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/k_cell_projection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer1_foc.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer2_mur.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer3_cs.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer4_cs_q.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer5_q.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer6_a.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer7_or.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer8_fda.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/layer9_coda_gtla.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_wdp/src/coda/pipeline.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/admission.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/authority.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/bridge_admission.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/bridge_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/coda_cs_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/coda_stack.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/continuum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/descent.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/errors.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/finite_qm_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/finite_shadow_exact.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/ledger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/probe.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/product_vertical_slice.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/spectral_layer_binding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/spectral_membrane.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/q/zeta.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/coda/types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/composition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/connection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/covering_edge_descent.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/agent_contract.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/ddc_alphabet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/ddc_trace.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/degree_tower.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/episode.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_wdp/src/ddc/motif.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/move_network.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/mub_cochain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/non_authority.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/op_verification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/parser.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/sprint_trajectory_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/ddc/transition_effects.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/difference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/distinct_image_completion.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/dyadic_character_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/empirical_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/empirical_repair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/balance_preserving_edits.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/finite_derivations.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/genesis_bell.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/genesis_construction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/guarded_chain_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/prime_rosetta_report.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/question_preserving_encoding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/sparse_guarded_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/examples/witnessed_reasoning_replay.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/fenchel_duality.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/finite_cost_report.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/functional_classification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/gauge_classification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_admission_execution.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_balance_transition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_bell.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_carrier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_computation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_construction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_future_compression.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_gauge_result.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_geometry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_guard_report.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_guarded_history.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_joint_dynamics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_marked_result.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_ongoing_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_passage.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_primitive_execution.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_questions.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_realification_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_refusal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_report_runtime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_report_runtime/tests.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_source_execution.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_translation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/genesis_transport_descent.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/guarded_chain_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/guarded_chain_transport/sparse.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/institution_ic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/institution.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/instrument_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/joint_support_recovery.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/kan_wdp_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/legacy_observer_adapters.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/legacy_six_observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_wdp/src/measurement_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/meron_field_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/meron_time_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/mutation_suite.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/observation_cost.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/observer_adapter_completeness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/observer_site.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/observer_world_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/obstruction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/path_kernel_gluing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/phi1_coda_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/phi1_d_sel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/po000_projection_obstruction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/policy_observer_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/presheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/descent_engine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/domain_adapters.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/finite_routing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/licensed_lift_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_0_admission.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_0_conformance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_0.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_algorithm_2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_candidate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/prime_scope.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/prime_algos/rosetta.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitive_axiomatics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/admission.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/cochain_presentation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/covering_edge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/family_bound.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/gauge_coupling_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/main.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/observer_carriers.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/projection_factor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/rational.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/replica_hierarchy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/retraction_geometry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/alpha_projection_obstruction/transfer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/automorphism.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/bin/genesis_replay.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/boundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/bounds.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/budget.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/candidate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/canonical.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/census.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/certificate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/certification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/closure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/context.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/enumeration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/event.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/export.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/hash.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/hidden.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/imposition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/judgment.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/license.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/main.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_wdp/src/primitives/mark.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/measure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/menu.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/minima.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_wdp/src/primitives/observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/obstruction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/omega.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/outside.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/panel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/profile.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/reading.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/refusal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/regime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/renaming.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/repair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/replay.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/response.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/retention.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/role.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/scope.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/separability.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/supply.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/support.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/terminal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/testkit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/token.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/tree.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/primitives/world.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/profile_evaluator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/proposal_admission_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/quantum_geometries.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/question_preserving_encoding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/rational_phase_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/relational_retention.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/retention.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/self_reference_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/solver_of_solvers.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/sql_normal_form.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/stochastic_package.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/tolerance_retention.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/wdp_kernel_check.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/wdp_lggr_chromatic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/wdp_rust_routes.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/wdp_source_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/witnessed_reasoning_replay.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_wdp/src/witnessed_reasoning.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_wdp/common/genesis_bell_cases.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/data/genesis_source_parity.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/data/native_history_cost_source.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/data/native_history_guard_source.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/data/wdp_finite_observation_certificates.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/data/wdp_joint_recovery_certificates.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/bridge_closure_ratio_lower.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/bridge_mub6_coverage.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/bridge_nc_identity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/bridge_wsc_nonselection.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/ch19_o04.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/dec_wdp_repin.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_five_4_general.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_g2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_g3.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_g4.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_g5.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/doc_msl_spacetime_limit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/gen_wdp_o02.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/gen_wdp_o03.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/gen_wdp_o04.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/gen_wdp_o05.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/mod.rs` | Test/Fixture | Submodule index |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/ms_po001_residual.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/ms_release.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_csq_character_classification.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_csq_pontryagin.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_day_3.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_day_4.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_day_5.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_day_6.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_day_7.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_next_2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_next_3.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_pfp25_catalog.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_pfp50_catalog.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_preflight.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_7d_sg_catalog.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_10_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_11.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_14_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_17_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_4.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_6_pr426.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_6.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_9_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_coda_prime.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_faithful_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_guarded_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_observer_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_pfp_interventions.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_progress_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_quotient_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_retention_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_odm_reuse_open.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_10.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_3.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_4.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_5.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_6.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_7.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_8.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_9.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c3.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c4.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c5.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c6.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c7.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c8.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_qp_c9.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_wdp_editorial.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_wdp_math_premises.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_wdp_release_checks.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/plan_wdp_review_closeout.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/po001_native_transport.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_kernel_kill.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_kernel_next_1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_kernel_next_2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_kernel_stub_1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_kernel.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p1_kill.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p1_next_1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p1_next_2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p2_kill.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p2_next_1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p2_next_2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p3_kill.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p3_next_1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p3_next_2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p3.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p4_kill.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p4_next_1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p4_next_2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p4.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p5_kill.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p5_next_1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p5_next_2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/prod_p5.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/rev_smrm_p1_loss.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/rev_smrm_p1_quotient.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/rev_smrm_p2_numeral.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/rev_smrm_p3_mine.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/rev_smrm_p4_future.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/sg_40.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/sg_48.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_21_16_fsp.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_21_16_majorana.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_21_16_mub6.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_21_16_wdp.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_21_8_lean_extension.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_field_theory_route.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_m4_remainder.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_t1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_t2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_t3.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_t4.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appm_t5.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appw_all_m_inertia.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appw_extinction_positivity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appw_gaussian_limits.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appw_joint_spatial_reconstruction.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appw_native_repair_bindings.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appw_uniform_volume.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appx_cost_formalization.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appx_joint_support.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_appx_report_domain.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_ch17_semiring_classification.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_ch23_next_test.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_chs_o01.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_chs_o02.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_chs_o03.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp1_02_residual.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp2_01_residual.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp4_02_residual.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp4_03.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp6_01_residual.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp7_03.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_dp8_01_residual.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_joint_continuum.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_o10_signed_measure_positivity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_o12_lean_analytic.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_o12_real_time.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_o12_theta_above_1_128.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_o12_xlm_comparison.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_o8_critical_scaling.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_o8_susceptibility.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_p2a_residual.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wdp_repair_policy.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wf_research_bind_hosts.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wf_research_bind_oeeis.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wf_research_bind_oewas.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wf_research_bind_prompts.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/derivation_controls/wf_research_bind_runner.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/admission_execution/inputs.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/admission_execution/receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/admission_execution/verifier.py.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/causal_certificates/antichain_problem.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/causal_certificates/five_edit_problem.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/coda_cs_q/mut_broken_factorization.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/coda_cs_q/mut_flipped_residual.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/coda_cs_q/mut_wrong_hash.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/coda_cs_q/pos_factorization_iff_on_image.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/coda_cs_q/pos_factorization_implies_fiber_constancy.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/coda_cs_q/reference/.gitattributes` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/coda_cs_q/reference/coda_cs_q_bridge_core.py.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/coda_cs_q/reference/test_coda_cs_q_engine.py.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/ddc_golden_cases.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/domain_packets.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/finite_shadow/mut_empty_shadows_refusal.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/finite_shadow/pos_finite_shadow_replay.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/finite_shadow/pos_oracle_needed_continuum.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/gauge_result/inputs.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/gauge_result/receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/gauge_result/verifier.py.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/genesis_derivation/model.py` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/genesis_derivation/observe.py` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/institution_ic/ic_institution_fixture.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/institution_ic/ic_institution_report.golden.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/marked_result/inputs.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/marked_result/receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/marked_result/verifier.py.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/primitive_execution/inputs.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/primitive_execution/receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/primitive_execution/verifier.py.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/source_execution/inputs.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/source_execution/README.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/source_execution/receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/source_execution/verifier.py.txt` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/source_replay_custody.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/fixtures/source_replay_receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/genesis_bell_joint.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/genesis_carrier.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/genesis_independence.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/genesis_joint_carrier.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/genesis_native_simulation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/genesis_passage_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/genesis_trace.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/primitives/fixtures/po000_mechanization_run.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/primitives/fixtures/README.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_wdp/primitives/genesis_fidelity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/primitives/mechanization_cross_check.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/primitives/review_adversaries.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/primitives/review_gauge_adversaries.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_admission_execution_oracle.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_coda_k_cell_input_bounds.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_coda_layers_1_to_9.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_coda_pipeline_flow.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_conformance_spine.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_finite_shadow_exact_fixtures.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_nine_layers.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_qm_finite_shadow_membrane_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_coda_q_spectral_membrane_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_covering_edge_descent.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_d_sel_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_authority_firewall.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_definite_integral_trace.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_episode_segmentation_and_motifs.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_finite_lambda_ledger_integration.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_move_network.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_parser_golden_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_projection_obstruction_demos.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_single_alphabet.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_step_row_v1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ddc_transition_effects_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_diagnostic_routing.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_dp1_presentation_query.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_dp3_gamma_reconciliation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_dp4_contractive_complement.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_dp5_square_root_enclosure.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_dp6_presheaf_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_dp8_quantum_geometry_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_dual_witness_multistage_descent.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_dyadic_character_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_evaluation_preorder.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_finite_instrument_replay.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_finite_routing.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_functional_classification.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_gauge_result_oracle.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_admission_execution.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_balance_transition.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_computation_extension.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_construction.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_context_restriction.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_future_compression.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_gauge_result.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_geometry_extension.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_guarded_history.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_marked_result.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_observer.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_ongoing_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_primitive_execution.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_questions.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_realification_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_source_execution.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_source_replay.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_genesis_transport_descent.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_guarded_chain_transport.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_institution_exhaustive.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_institution_ic.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_institution_kernel.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_ising_cycle_repair.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_legacy_adapter_predicate_countermodels.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_legacy_observer_adapters.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_legacy_six_observer.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_linear_sensing_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_marked_result_oracle.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_meron_analytic_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_meron_field_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_meron_observable_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_meron_source_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_meron_time_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_native_history_cost.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_native_history_guard.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_native_owner_compatibility.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_observation_scope.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_observer_world_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_po000_operator_observer.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_po000_projection_obstruction.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_policy_observer_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_prime_descent_engine.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_prime_majorana_detector_adequacy.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_prime_rules_end_to_end.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_primitive_execution_oracle.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_profile_evaluator.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_proposal_admission_bridge.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_qm_route.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_quantum_geometry_exact.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_quantum_measurement_packet.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_question_preserving_encoding.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_rational_phase_gauge.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_residual_family.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_self_reference_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_semiring_coarse_graining.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_source_execution_oracle.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_sparse_simplex_scaling_benchmark.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_sql_normal_form_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_wdp_joint_support_recovery.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_wdp_lggr_chromatic.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_wdp_observation_completion_and_cost.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/test_witness_valuation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/wdp_rust_routes.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/wdp_source_packet.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/witnessed_reasoning_replay.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_wdp/witnessed_reasoning.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_wdp_action_host/` (2 crate files; 0 `tests/omega_wdp_action_host/` files)

- **Scope summary:** Minimal JSON stdin/stdout action host CLI over `omega_wdp`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_wdp_action_host/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_wdp_action_host/src/main.rs` | Crate | CLI binary entrypoint |

#### `omega_engine/crates_rs/omega_quantum_physics/` (203 crate files; 109 `tests/omega_quantum_physics/` files)

- **Scope summary:** Finite-dimensional QM: states, CPTP channels/instruments, Born pairing, stabilizer codes, Bell/contextuality

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_quantum_physics/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_quantum_physics/src/adaptive_integrator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/algebraic_qft.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/ancilla_capacity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/anyon_model.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/anyon.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/atomic_dirac_lamb_hartree_fock.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/bell_state.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/bin/emit_pfp_workpads.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_quantum_physics/src/bipartite_operator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/branch_finegraining.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/busch_effects.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/cancellation_certificates.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/carrier_tests.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/chain_histories.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/classical_storage.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/classical_structure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/cochain_repair_code.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/coherent_interference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/commutator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/commuting_observables.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/completely_positive_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/complex_realification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/complex_structure_selector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/composition_quantum_bound.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/composition_tensor_mub.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/composition_tomography.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/contextuality_obstruction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/continuous_time_locality_limit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/continuum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/cptp_channels_stinespring.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/cptp_trajectory_verifier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/dagger_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/decoherence_functional.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/density_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/derivation_dag_witnesses.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/difference_transport_channel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/dirac_gamma_admission.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/dynamics_dichotomy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/dynamics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/embedding_relativity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/engine_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/entanglement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/entropy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/everett.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/exact_channel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/exact_entropy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/exact_hermitian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/exact_instrument.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/exact_operator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/feynman_diagram.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/fidelity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/finite_bell_extension.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/finite_bell_preparation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/finite_chsh_correlations.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/finite_geometry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/finite_report_dynamics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/finite_schrodinger_step.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/finite_spinfoam.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/four_wall_reconstruction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/frame_function_polytope.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/frobenius_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/gauge_cochain_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/gaussian_frame_readout.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/ghz_state.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/graded_path_sum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/grover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/growth_refinement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/heisenberg_picture.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/heisenberg_representation_uniqueness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/hermitian_spectral.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/higher_dim.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/hilbert_space.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/holonomy_interference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/instrument_repeatability.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/instruments.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/kochen_specker.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/kraus_operators.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/lattice_dirac_doubling.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/lattice_gauge_manybody_benchmark.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_quantum_physics/src/local_operator_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/majorization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mass_phase_embedding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/measurement_update.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/measurement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/meron_source_field.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/meron_spatial_source.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/meron_time_refinement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/modular_tensor_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/carrier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/char_two_weyl_board.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/char_two.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/composite_completion_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/composite_controls.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/composite_tensor_family_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/composite.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/d10_controls.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/dimension_stratification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/finite_projector_control.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/gtmur_projector_ledger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/hilbert_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/non_cyclic_falser.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_gauss_certificate_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_power_controls.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_power_field_theorem_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_power_parametric_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_power_weyl.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime_weyl.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/odd_prime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/prime_controls.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/prime_power_gtmur_boundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/projector_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/mub/spectral_lift.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/no_cloning.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/no_signalling.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/norm_approximation_frontier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/observable.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/operational_axiom_selection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/packed_hermitian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/pair_exchange_characters.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/pairing_audit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/parity_context_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/path_integral.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/pauli_context_table.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/pauli_spin_statistics_graph.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/pauli.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/perturbation_theory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/phase_averaged_shadow.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/phase_blind_quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/phase_estimation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/phase_readout.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/population_shadow.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/power_rule_outcomes.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/process_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/product_defect_bound.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/projective_preservers.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/purification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/qddc.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/qed_weak_hadronic_finite_maps.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_channel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_correlation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_entropy_cone.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_hamiltonian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/algebraic_bound_state_spectra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/electroweak_dfm_weinberg_control.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/finite_qm_expressibility_and_measurement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/foundational_derivation_closure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/page_wootters_tsirelson_wigner.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/page_wootters_tsirelson_wigner/cyclotomic_rings.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/qcd_beta0_wilson_confinement_control.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/ravera_dfm_finite_to_continuum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/vacuum_polarization_lamb_shift.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_mutual_information.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_regge_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_relative_entropy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_state.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quantum_walk.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/quaternion_gauge_shadow.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/qubit_bloch_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/r_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/refinement_subsystem_tower.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/regge_gravity_ghz_chern_finite_maps.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/relative_state_branching.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/repair_capacity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/residual_density_calculus.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/richardson.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/s_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/scattering_amplitude.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/sector_conditioning.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/separating_predictions.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/shor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/signed_sampling.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/simplicial_entropy_schedule.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/spin_area_spectrum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/spin_structure_obstruction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/stabilizer_code_distance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/stinespring_dilation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/stochastic_unitary_boundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/superselection_sector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/teleportation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/tensor_commuting_correlation_frontier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/threshold_repair_certificate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/time_sliced_action_shadow.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/tomography.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/topological_quantum_computing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/toric_code.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/tower_topological_completion.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/tower_walk_validator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/tower.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/trace_distance_quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/trace_norm_certificate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/trace_observer_certificate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/transport_isometry_orbits.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/u1_gauge_triviality.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/u1_graph_connection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/unitary_operator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/w_state.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/wigner.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_quantum_physics/src/yang_baxter_equation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_quantum_physics/adversarial_challenge_m4.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/adversarial_challenge_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/ancilla_capacity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/authority_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/bench_packed_vs_cmatrix.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/boundary/mermin_peres_parity_obstruction.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/carrier_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/challenger_2_adversarial_suite.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/channels/channels_as_stochastic_kernels.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/channels/completely_positive_import_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/channels/cptp_trace_norm_geometry.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/channels/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/channels/support.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/channels/trace_norm_transport_audit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/classical_storage.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/complex_tensor_realification.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/composition_quantum_bound.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics_completion.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/feynman_finite_shadow_histories.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/finite_path_sum_graded_transport.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/hamiltonian_generator_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/schrodinger_finite_shadow.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/unitary_finite_shadow.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/dynamics/weighted_transport_calculus.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/bit_shadow.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/finite_bell_bounds.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/product_non_factorization.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/entanglement/separability_witness.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/exact_channel_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/exact_instrument_finite.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/fidelity_diagonal_agreement.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/finite_bell_extension.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/finite_bell_preparation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/fixtures/pfp_workpads/bell_panel_m4_povm_workpad.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_quantum_physics/fixtures/pfp_workpads/cabello_contextuality_holonomy_workpad.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_quantum_physics/fixtures/pfp_workpads/qubit_m2_povm_workpad.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_quantum_physics/fixtures/pfp_workpads/rational_interval_workpad.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_quantum_physics/fixtures/pfp_workpads/werner_purity_budget_workpad.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_quantum_physics/fixtures/qm_020_golden_receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/descent_census.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/hilbert_cochain_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/quantum_carrier_primitive_difference.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/repair_cofiber_banach_shadow.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/foundations/state_effect_pairing_audit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/genesis_realification_bridge.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/gleason_finite_context.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/groups_completion.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/instrument_repeatability.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/everettian_relative_state_contact.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/formal_possibility_promotion_error.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/interpretations_as_authority_shadows.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/quantum_interface_descent_audit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/interpretations/typed_authority_boundary_suite.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/measurement_exact_laws.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/meron_analytic_response.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/meron_source_field.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/meron_spatial_source.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/meron_spin_and_observable.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/meron_time_refinement.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/mub_certificate_boundaries.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/mub6_non_cyclic_falser.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/mutation_kill_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/no_signalling_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/packed_hermitian_contract_and_blas_suite.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/pauli_phase.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/phase_readout_nonselection.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/po000_projection_retraction_born_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/projective_history_mub6.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/projective_preservers.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/qddc.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/qm_020_hilbert_lift_derivation_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/qm_certification_regressions.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/general_relativity_kinematical_shadows.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/loop_quantum_gravity_kinematical_shadows.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/support.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/repair_and_gravity/threshold_repair_certificates.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/representation/dirac_equation_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/representation/gell_mann_hartle_decoherence.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/representation/heisenberg_picture_shadow.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/representation/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/representation/spinor_structure_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/representation/support.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/representation/trace_zero_commutator.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/review_numeric_boundaries.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/signed_sampling_extension.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/states_channels_exact_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/holonomy_structured_superposition.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/interference_as_the_non_l1_resource.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/support.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/superposition/the_u1_selector.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/born_power_rule_pairing.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/main.rs` | Test/Fixture | CLI binary entrypoint |
| `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/noncommutative_readout_algebra.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/quadratic_readout_interference.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/unitary_dynamics_import_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/synthesis/universal_boundary_synthesis.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/test_adaptive_cluster_fusion.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/test_general_order_bound.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/test_jordan_lie.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/test_operator_2cell_closure.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_quantum_physics/trace_observer_source.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_mub/` (165 crate files; 289 `tests/omega_mub/` files)

- **Scope summary:** d=6 MUB cover verifiers, degree 2/4/6/8 SDP moment ledgers, Karlsson/Haagerup/Tao/Szollosi charts, PyO3 `cdylib`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_mub/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_continuous_manifold_residue.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_deep_run.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_dita_seed_cover.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_grand_unified_verifier.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_haagerup_cover.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_karlsson_volume_cover.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_quadratic_lift.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_szollosi_deltoid_cover.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_szollosi_triad_search.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_tao_confluence_verifier.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub_tao_cover.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub6_conj2_verifier.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub6_gap_solver.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub6_prompt05_campaign_checks.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/mub6_smale_sentry.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/omega_mub_emit.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/bin/omega_mub_verify_all.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_mub/src/deep_run/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_mub/src/deep_run/tests.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/fixtures/d6_exact_deformation_invariance_probe.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/d6_exact_path_b_gate_candidates.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/d6_exact_second_basepoint_probe.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/balanced_quadratic_coefficients_20261011.jsonl` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_flat_extension_rank_obstruction_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_karlsson_volume_cover.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_szollosi_executable_system.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_szollosi_gauged_executable_system.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_szollosi_gauged_lean_coefficients.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_szollosi_lean_coefficients.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_4_gap_propagation_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a10_global_cover_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a11_orbit_exhaustiveness_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a12_smale_sentry_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a13_grand_synthesis_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a2_deltoid_cusp_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a8_collar_boundary_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_a9_haagerup_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_b2_global_gluing_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_b3_manifold_integration_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub_target_g1_matolcsi_conjecture2_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/mub6_prompt05_campaign_receipt.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/quadratic_lift_coefficients_20261011.jsonl` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/fixtures/legacy_mub6_artifacts/source_manifest.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_collar_boundary.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_constants.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_continuous_chaining.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_continuous_manifold_residue.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_deltoid_cusp.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_g1_variety.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_gap_propagation.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_gap_solver.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_global_gluing.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_grand_synthesis.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_haagerup.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_karlsson_volume_cover.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_manifold_integration.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_moment_ledger.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_orbit_exhaustiveness.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/mub6_szollosi_deltoid_cover.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/fixtures/omega_mub_verify_all.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_mub/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_mub/src/omega_native/basis_gluing_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/campaign/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_mub/src/omega_native/census/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_mub/src/omega_native/char_two_parametric_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d10_gtfoc_cross_validation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d10_wall_status.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_curvature_cochain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_deformation_invariance_probe_b.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_deformation_invariance_probe.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_lift_repair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_maurer_cartan.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_obstruction_cohomology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_path_b_gate_candidates.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_second_basepoint_probe.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_sos_gram.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_sos_real.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_sos.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_exact_tangent_obstruction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_gtfoc_wall_cross_validation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/d6_sos_float_sdp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/dual_witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/exact/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_mub/src/omega_native/extension.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/float_check/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_mub/src/omega_native/global_atlas.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/gtfoc_float_wall.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/gtor_gttc_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/local_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_atlas_c2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_balanced_table_replay.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_basis_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_basis_extension_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_chm_registry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_claim_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_collar_boundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_collar_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_collar_solver.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_constants.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_chaining/anchor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_chaining/curve.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_chaining/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_homotopy_solver.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_continuous_manifold_residue.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_cover_run.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_cover_tree.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_cyclotomic_enclosure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_degree2_sdp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_degree4_sdp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_degree6_sdp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_degree8_sdp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_deltoid_cusp_asymptotics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_deltoid_cusp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_dita_seed_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_f6_chart.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_f6_external_b3.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_field.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_firewall.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_fixtures.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_flat_extension_certifier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_frame_potential.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_g1_variety.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_gap_propagation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_global_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_global_gluing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_grand_synthesis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_groebner_slice_solver.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_haagerup_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_haagerup.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_hyper_gramian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_interval_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_karlsson_volume_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_manifold_integration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_matolcsi_weiner_conj2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_matrix_residuals.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_matrix6.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_moduli_atlas.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_moment_ledger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_multi_chart_cocycle.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_nerve_chaining.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_normalized_triples.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_orbit_exhaustiveness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_prompt05_campaign_checks.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_quad_sdp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_quadratic_lift.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_r1_parametric_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_r7_positivstellensatz_solver.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_smale_sentry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_sporadic_chm_solver.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_szollosi_deltoid_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_szollosi_executable.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_szollosi_t5_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_tao_chart.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_tao_confluence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_tao_cover.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_tao_obstruction_solver.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/mub6_zerorel_variety.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/operator_ladder.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/omega_native/szollosi_triad_solver.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/primitive_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_mub/src/python.rs` | Crate | PyO3 cdylib Python binding module |
| `omega_engine/crates_rs/omega_mub/src/runtime_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_atlas_c2_report_20260724.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk0_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk1_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk10_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk11_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk12_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk13_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk14_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk15_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk16_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk17_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk18_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk19_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk2_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk20_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk21_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk22_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk23_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk24_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk25_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk26_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk27_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk28_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk29_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk3_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk30_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk31_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk32_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk33_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk34_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk35_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk36_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk37_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk38_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk39_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk4_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk40_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk41_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk42_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk43_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk44_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk45_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk46_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk47_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk48_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk49_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk5_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk50_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk51_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk52_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk53_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk54_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk55_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk56_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk57_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk58_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk59_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk6_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk60_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk61_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk62_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk63_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk7_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk8_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_16_neigh_delta_1_1000_presplit6_chunk9_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_8_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_0_8_neigh_delta_1_1000_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk0_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk1_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk10_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk11_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk12_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk13_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk14_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk15_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk16_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk17_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk18_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk19_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk2_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk20_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk21_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk22_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk23_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk24_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk25_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk26_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk27_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk28_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk29_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk3_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk30_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk31_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk32_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk33_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk34_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk35_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk36_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk37_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk38_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk39_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk4_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk40_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk41_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk42_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk43_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk44_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk45_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk46_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk47_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk48_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk49_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk5_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk50_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk51_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk52_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk53_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk54_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk55_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk56_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk57_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk58_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk59_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk6_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk60_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk61_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk62_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk63_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk7_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk8_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_0_neigh_delta_1_1000_presplit6_chunk9_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_16_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_16_16_neigh_delta_1_1000_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_0_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_0_neigh_delta_1_1000_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_gauge_fixed_5_torus_presplit6_merged_complete.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk0_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk1_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk10_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk11_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk12_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk13_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk14_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk15_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk16_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk17_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk18_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk19_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk2_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk20_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk21_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk22_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk23_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk24_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk25_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk26_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk27_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk28_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk29_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk3_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk30_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk31_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk32_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk33_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk34_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk35_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk36_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk37_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk38_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk39_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk4_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk40_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk41_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk42_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk43_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk44_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk45_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk46_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk47_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk48_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk49_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk5_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk50_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk51_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk52_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk53_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk54_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk55_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk56_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk57_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk58_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk59_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk6_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk60_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk61_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk62_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk63_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk7_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk8_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/dita_seed_F6_8_8_neigh_delta_1_1000_presplit6_chunk9_depth32.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/f6_y2q_base_mu_lattice_exhaustion_24x24_20260724.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/gauge_fixed_5_torus_cover_certificate_20260620.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/gauge_fixed_5_torus_moduli_delta_1_1000_cover_certificate_20260621.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/grand_unified_mub6_verification_receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/kernel_reflection_1024_box_complex_dita_0_16.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/kernel_reflection_haagerup_h6_box_cover.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/kernel_reflection_pilot_dita_0_8_narrow_cell.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/kernel_reflection_pilot_dita_0_8_wide_cell.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/kernel_reflection_scaled_64_box_complex_dita_0_8.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/kernel_reflection_tao_s6_box_cover.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/lane_v2_python_verification_receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/lane_v3_adversarial_soundness_audit_20260917.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_continuous_manifold_residue_cover.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_deltoid_cusps.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_frame_potential.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_hyper_gramian_sdp.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_karlsson_collar_cover.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_karlsson_volume_cover.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_quad_sdp_certificate.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_szollosi_deltoid_cover.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_tao_confluence_receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub6_chm_registry_enc1147_20260724.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub6_conj2_verification.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub6_frontier_report.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub6_iteration_residual_20260724.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub6_path_b_gate_candidates_20260725.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub6_r1_parametric_cover_design_20260725.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/mub6_second_basepoint_campaign_20260725.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/omega_mub_verify_all_receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/artifacts/szollosi_triad_search_receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/finite_core_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/fixture_receipts.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/fixture_receipts.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/fixtures/mub_moment_sdp_ledger_fixtures.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/fixtures/pr60_degree6_diagnostics.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_mub/float_census.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/grand_unified_verifier_test.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/haagerup_cover_test.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/lane_v3_soundness_audit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/mub6_backdoor_gate.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/mub6_firewall_e2e.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/s16_003_ownership_firewall.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/s16_003_runtime_adapter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/szollosi_triad_search.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/tao_cover_test.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_adversarial_l1_solver.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_collar_solver.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_continuous_manifold_residue.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_degree2_sdp.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_degree4_sdp.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_degree6_sdp.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_degree8_sdp.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_deltoid_cusp_asymptotics.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_frame_potential_verifier.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_hyper_gramian_verifier.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_karlsson_volume_cover.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_manifold_integration.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_matrix_residuals.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_moment_ledger.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_mub6_prompt05_campaign_checks.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_multi_chart_cocycle.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_nerve_chaining.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_omega_mub_verify_all.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_quad_incompatibility_verifier.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_symbol_game_host.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_szollosi_deltoid_cover.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_tao_confluence_verifier.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_3_normalized_triples.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_4_gap_propagation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a1_collar_cover.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a10_global_cover.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a11_orbit_exhaustiveness.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a12_smale_sentry.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a13_grand_synthesis.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a2_deltoid_cusp.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a5_cover.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a6_tao_chart.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a7_zerorel_variety.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a8_collar_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_a9_haagerup.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_b1_continuous_chaining.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_b2_global_gluing.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/test_target_b3_manifold_integration.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_mub/zero_float_shared_modules.rs` | Test/Fixture | Rust integration/parity test |

### 5.2 Transitive Workspace Crates (15 Crates — 765 Crate Files + 163 Test Files)

#### `omega_engine/crates_rs/constants/` (3 crate files; 1 `tests/constants/` files)

- **Scope summary:** Floating-point epsilon constants + `ExactDecimalScale` up to 38 decimal places

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/constants/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/constants/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/constants/src/numeric_constants.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/constants/scale_integration.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_types/` (103 crate files; 21 `tests/omega_types/` files)

- **Scope summary:** Shared IDs, hashes, `AuthorityEffect`, `Outcome`, `Refusable`, `ExactDomain`, `DdcOp`, `DetectorCapacityEvidence`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_types/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_types/src/analysis_kernel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/architecture_loop.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/authority_effect_label.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/authority_index.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/authority_lattice.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/authority.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/calculus_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/candidate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/category_base.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/category_errors.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/causal_trace.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/ceiling.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/closure_defect.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/coherence_structures.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/coherence_world.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/context_outcome.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/ddc_op.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/descent_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/detector_adequacy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/diagnostic_vector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/discrete_bundle.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/domain_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/dual_witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/epistemic_sieve.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/evaluation_trajectory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/everett_dag_state.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/exact_domain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/execution_record.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/expr.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/failures.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/fda.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/finite_causal_poset.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/fragment_delta.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/fragment_importance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/fredholm_index.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/gauge_sep_cert.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/gf2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/index_build_error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/infinity_groupoid.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/integral_test.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/invariant_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/ir.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/jcs.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/l1_projected_vector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/labeled.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/lanczos_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/lattice_region.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_types/src/linear_algebra_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/mcts_scheduler.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/monoidal_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/morphism_id.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/node_id.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/observer_comparison.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/observer_family.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/observer_quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/obstruction_mass.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/operator_metadata.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/operator_signature.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/operator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/power_series.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/prime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/primitive_difference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/proof_state.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/python_alnum_v1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/python_case_v1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/python_unicode_v1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/python_unicode.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/q_continuum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/quotient_mass.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/reasoning_kernel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/refinement_tower.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/refusal_class.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/refusal_monad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/routing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/s_level.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/safe_step_result.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/sign_cancellation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/sign_graph_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/sign_topology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/sign_value.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/solver_config.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/solver_error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/status_vocabulary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/string_topology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/structural_intake.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/symplectic_witnesses.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/terminal_status.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/tolerant_float.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/trace_artifact_id.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/trace_artifact.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/trace_step.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/utc_text.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/verdict_encoding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/xi_diagnostic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_types/src/zero_sum_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_types/authority_run_composition.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_types/context_outcome.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome/outcome_map.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome/refused_cap_exceeded.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome/residual_compute_unknown.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome/residual_no_known_answer_work_units.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome/residual_time_microusd.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome/resolved_feasible.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome/resolved_infeasible.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome/stopped_operator.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/python_alnum_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/python_case_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/python_repr_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/fixtures/python_unicode_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_types/labeled.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_types/python_alnum_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_types/python_case_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_types/python_repr_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_types/python_unicode_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_types/refinement_tower_receipts.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_types/verdict_encoding.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_kernel/` (15 crate files; 3 `tests/omega_kernel/` files)

- **Scope summary:** Tier-0 workspace-dep-free substrate: `Exact` rationals, domain-separated `Digest`, `ObserverId`, `Interval`, `OperationLimits`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_kernel/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_kernel/src/bounded_rational.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/digest.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/elementary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/evidence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/exact.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/interval.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/jcs.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_kernel/src/obligation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/observation_partition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/receipt_envelope.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/resource_limits.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_kernel/src/square_root_enclosure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_kernel/digest_domain_contract.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_kernel/exact_enclosures.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_kernel/receipt_envelope.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_functional/` (41 crate files; 10 `tests/omega_functional/` files)

- **Scope summary:** Canonical functional evaluators (`Phi1`..`Phi4`, `Gamma2`, `Xi`, `MubFeasibilityWallFunctional`)

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_functional/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_functional/src/aggregation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/ast_dependency_complex_golden.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_functional/src/ast_dependency_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/binary_degree.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/born_probabilities.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/circle_piecewise_linear.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/decoherence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/distinguishability.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/dual_verification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/factory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/finite_family_bound.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/gamma_reconciliation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/gamma2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/l1_seminorm.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_functional/src/loss_curvature.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/mub_feasibility_wall.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/normal_projection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/norms.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/observer_gauge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/operator_trace_closure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/path_error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/phi1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/phi2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/phi3.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/phi4.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/product_distance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/projection_leakage.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/projection_transfer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/protected_linear_quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/regime_obstruction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/residual_splitting.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/residual.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/simplicial_defect.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/trace_diagnostics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/transport_amplitude.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/weighted_l1_norm.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/wire.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_functional/src/xi.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_functional/circle_piecewise_linear.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_functional/dependency_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_functional/fixtures/finite_hermitian_spectrum.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_functional/fixtures/functional_factory_vectors.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_functional/fixtures/state_trace_distance.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_functional/loss_curvature.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_functional/mub_feasibility_wall_evidence_api.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_functional/observer_transport.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_functional/ownership_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_functional/projection_leakage.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_solvers/` (69 crate files; 40 `tests/omega_solvers/` files)

- **Scope summary:** Exact simplex, Farkas, network simplex, Gomory-Hu, Hodge rational decomposition, SAT/UNSAT core, Mayer-Vietoris, CRN

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_solvers/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_solvers/src/bin/solve_graph_phi1.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_solvers/src/cert_channel_capacity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_claim_terms_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_admission.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_c011_golden.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_solvers/src/cert_cohomology_c011.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_hodge_decomp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_lggr_soundness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/bqnf_cochain/bqnf_extrema.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/bqnf_cochain/bqnf_fsign.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/bqnf_cochain/bqnf_repair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/bqnf_cochain/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/bqnf_cochain/pyval.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/bqnf_cochain/sales_cochain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/bqnf_cochain/store.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/bqnf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/chase.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/finite_dpo.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/micnf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/pyrepr.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/relational.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/tsnf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/wire.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_phi1_distribution.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/cert_reasoning_gates.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/compliance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/data_cochain_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/data_computation_carrier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/data_difference_ledger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/data_hodge_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/data_repair_packet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/finite_belief_game.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/finite_stream_interpreter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_solvers/src/router_plan_grammar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/router_structure_extension.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/router_swarm_learning_client.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_cohomology_mayer_vietoris.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_cohomology_quotient_phi1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_cohomology_sheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_cohomology_simplicial_l1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_cohomology_splitting.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_convex_farkas_feasibility.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_convex_finite_hull.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_convex_vertex_enum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_crn_deficiency.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_descent_gradient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_f2_cubic_fibre_peel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_fixpoint_operator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_flow_gomory_hu.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_flow_network_simplex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_gauge_yang_mills.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_graph_phi1_distance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_graph_reconciliation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_hodge_rational_decomp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_lp_bounded_candidate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_lp_exact_simplex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_lp_phi1_boundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_lp_phi1_quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_lp_standard_form.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_neville_aitken_enclosure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_quantum_lefschetz_thimble.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_sat_dpll.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_sat_multiscale_repair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_sat_unsat_core.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_spectrum_laplacian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_solvers/src/solver_spectrum_periodic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_solvers/blind_spot_capacity_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/bounded_l1_allocation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/bqnf_cochain_bqnf_fsign.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/bqnf_cochain_pyval.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/bqnf_cochain_quantile_boundaries.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/bqnf_cochain_store.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/bqnf_cochain_streams.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/claim_terms_gate_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/conformance_phi1.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/convex_geometry_denominators.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/dead_module_audit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/f2_cubic_fibre_peel.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/f2_cubic_fibre_published_tables.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/finite_belief_game.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/finite_computation_extension.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/finite_stream_interpreter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/fixtures/phi1_l1_boundary_parity.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_solvers/fixtures/python_normal_forms_v1.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_solvers/hodge_false_green_kill.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/hodge_packet_binding.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/lggr_soundness_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/network_simplex_basic.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/network_simplex_hardening.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/normal_forms_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/obl1a_distribution_bound_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/obl1a_sharp_distribution_bound_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/periodic_refinement_spectrum_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/phi1_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/phi1_carrier_validation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/plan_grammar_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/q_solver_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/rational_cut_tree.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/reaction_network.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/reasoning_gates_stage8.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/refinement_spectrum_conformance.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/reverse_search_vertices.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/solver_integration.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/solver_parity.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/swarm_learning_stage9.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_solvers/test_neville_aitken_enclosure.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_linear_algebra/` (83 crate files; 17 `tests/omega_linear_algebra/` files)

- **Scope summary:** Cargo pkg `linear_algebra`: generic `BasicMatrix<T>`, Bareiss/RREF, Smith normal form, LDLT, Pfaffian, Regge exact

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_linear_algebra/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_linear_algebra/src/backend/basic_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/backend/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_linear_algebra/src/basic_matrix_serde.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/basis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/change_basis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/choice.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/contract_property_witnesses.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/determinant.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/characteristic_polynomial.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/commutant.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/complex_tensor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/complex_tensor/tests.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/congruence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/elimination.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/involution.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/laws.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/neville_aitken.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/ordered.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/pseudoinverse.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/rational_bareiss.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/second_order_jet.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/tensor_projector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_field/test_support.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_ldlt.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_pfaffian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/exact_repair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/finite_cochain_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/gauge_pair_table.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/gauge_pair_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/hermitian_eigen.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/image_kernel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/complex_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/density.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/eigen.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/gram_schmidt.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/graph_laplacian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/hermitian_mul_blocked.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/hermitian_mul.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/homology_basis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/image_kernel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/incidence_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/l1_additivity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/module.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/norm.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/projector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/rank.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/sparse_operator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/support_operations.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/vec_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/vec_monoidal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/vec_types.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/vector_space.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/linear_observer_presentation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/packed_hermitian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/pair_table_canonical.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/proof.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/bivector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/cayley_menger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/gaussian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_linear_algebra/src/regge_exact/so4.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/row_constraint_implication.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/scalars.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/self_adjoint.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/semiring_lumpability.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/semiring_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/similarity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/smith_normal_form.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/tensor/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_linear_algebra/src/tensor/partial_transpose.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/tensor/tensor_view.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/tensor/tensor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/vector/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_linear_algebra/src/vector/row_vector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/vector/vector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/vector/view_mut.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_linear_algebra/src/vector/view.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_linear_algebra/adr001_exact_row_reduction_generic.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/basic_matrix_serialization.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/contract_cases_basic_matrix.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/decorated_pair_orbits.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/exact_field_cross_validation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/exact_ldlt.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/exact_pfaffian.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/finite_cochain_map.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/gauge_pair_table.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/gauge_pair_transport.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/linear_observer_presentation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/pair_table_canonical.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/pair_table_transport.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/principal_minors_boundary.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/qm_complex_regression.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/row_constraint_implication.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_linear_algebra/second_order_jet.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_homology/` (129 crate files; 19 `tests/omega_homology/` files)

- **Scope summary:** Chain/cochain complexes, `cycle_basis`, `f2_cohomology`, `simplicial`, perturbation, permutohedral, TDA shells

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_homology/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_homology/src/a_infinity_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/alpha_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/barcode.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/block_embedding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/bockstein_homomorphism.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/bottleneck_distance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/boundary_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/boundary_trace.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/boundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cap_product.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/carrier_manifest.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/carrier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cech_gate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cell_grammar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/certificates.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/chain_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/chain_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/chain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/clearing_optimization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/clique_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/coboundary_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/coboundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cochain_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cochain_primitive_difference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cochain_realization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cochain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cocycle.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/coefficient_domain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cohomology_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cohomology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/contract_property_witnesses.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cup_product.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cycle_aware.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cycle_basis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cycle_space_projector.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cycle.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/cyclic_phase.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/declared_incidence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/deformation_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/dgla.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/diagram_plotting.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/dipha_io.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/directed_multigraph.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/discrete_morse_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/discrete_morse_function.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/dowker_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/e_infinity_operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/errors.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/exact_betti.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/exact_carrier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/f2_cohomology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/filtered_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/filtration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/finite_cliques.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/finite_directed_graph.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/finite_poset.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/finite_rational_homology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/gradient_path.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/graph_carrier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/graph_coloring.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/graph_f2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/gudhi_io.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/hash.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/hashing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/homological_contract_alignment.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/homological_perturbation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/homology_class.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/homology_computer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/homology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/ids.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/integral_chain_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/integral_chain_equivalence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/interleaving_distance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/join_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/l_infinity_operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/lambda_graph.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/lefschetz.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_homology/src/link_star.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/mapping_cone.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/mapping_cylinder.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/matrix_reduction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/maurer_cartan.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/mayervietoris_ss.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/morse_smale.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/numerical_dual_witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/observed_2category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/permutohedral.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/perseus_io.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/persistence_diagram.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/persistence_pairing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/persistent_homology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/ph_matrix_reduction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/phat_io.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/poset_census.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/presentation_symmetry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/primal_residual.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/primitive_decomposition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/relative_chain_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/relative_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/relative_homology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/representative_cycle.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/restriction_dga.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/scalar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/serialization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/serre_spectral_sequence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/simplicial.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/smith_normal_form.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/sparse_filtration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/spectral_sequence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/square_lattice.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/subdivision.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/suspension.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/tests/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_homology/src/transition_scorer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/tree_cochain_loop.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/tree_cochain_wire.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/tree_cochain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/trichotomy_witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/twist_algorithm.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/upper_triangular_pairs.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/vietoris_rips.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/wasserstein_distance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/witness_complex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homology/src/witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_homology/cell_grammar_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/cycle_basis.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/declared_incidence.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/f2_cohomology_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/finite_poset_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/finite_rational_homology.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/fixtures/carrier_manifest_v2.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_homology/fixtures/pfp_tree_cochain_goldens.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_homology/gf2_cross_crate_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/golden_carrier_manifest_v2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/homological_perturbation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/homology_grammar_unit.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/integral_chain_equivalence.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/minimum_sweep_contraction.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/observed_incidence.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/permutohedral_contraction.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/restriction_dga.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/square_lattice_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_homology/tree_cochain_goldens.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_holonomy/` (13 crate files; 8 `tests/omega_holonomy/` files)

- **Scope summary:** Cell complexes, discrete connections, curvature commutators, `ConnectionLaplacian`, `signed_transport`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_holonomy/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_holonomy/src/connection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/curvature.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/functional_graph.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/gauge_fixing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/gauge_quotient.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/graph.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/holonomy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/laplacian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_holonomy/src/matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_holonomy/src/signed_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_holonomy/adversarial_challenge_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_holonomy/boundary_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_holonomy/gauge_fixing_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_holonomy/laplacian_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_holonomy/mutation_kill_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_holonomy/signed_transport_extension.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_holonomy/soviet_allocation_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_holonomy/unit_tests.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_sheaf_theory/` (23 crate files; 6 `tests/omega_sheaf_theory/` files)

- **Scope summary:** Alexandrov poset sites, Cech `H^0`/`H^1`, presheaf equalizers, `epistemic_observer`, `finite_report_gluing`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_sheaf_theory/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_sheaf_theory/src/cech.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/descent.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/lp.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/model.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/parity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/presheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/epistemic_observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/exact_sequence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/functors.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_sheaf_theory/src/open_set.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/presheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/sheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/sheafification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/site.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/stack.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/stalk.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/structure_sheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_sheaf_theory/src/torsor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_sheaf_theory/empirical_presheaf.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_sheaf_theory/epistemic_observer.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_sheaf_theory/finite_report_gluing.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_sheaf_theory/fixtures/epistemic_no_go/empirical_models.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_sheaf_theory/review_regressions.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_sheaf_theory/test_sheaf_governance_contracts.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_number_theory/` (38 crate files; 14 `tests/omega_number_theory/` files)

- **Scope summary:** Exact scalars: `BigRational`, cyclotomic fields `Cyc5`..`cyclotomic120`, `Polynomial`, `Quadratic`, `RealEmbedding`, `GF(p^k)`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_number_theory/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_number_theory/src/algebraic_real.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/binary_field.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/certified_angles.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/character_sums.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/circle_haar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/cyclotomic_field.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/cyclotomic_integer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/cyclotomic_ordered.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/cyclotomic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/cyclotomic120.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/cyclotomic28.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/cyclotomic44.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/cyclotomic52.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/dyadic_presentation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/finite_field.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/four_squares.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/gaussian_norm.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/gaussian_regular.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/gf2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/integer_factorization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_number_theory/src/polynomial_factorization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/polynomial_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/polynomial.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/power_basis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/power_series.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/quadratic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/radical_sum.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/rational_circle.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/rational_turns.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/rational.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/real_embedding.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/residue.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/scalar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/sums_of_squares.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/test_support.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_number_theory/src/vanishing_sums.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_number_theory/certified_angles.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/cyclotomic_ring_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/cyclotomic_scalar_laws.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/cyclotomic24_identities.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/dyadic_presentation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/factorization_residue.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/finite_field_character_sums.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/fixtures/dyadic_source_oracle.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_number_theory/fixtures/README.md` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_number_theory/gaussian_regular.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/gf2_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/involution_hermitian_laws.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/polynomial_map.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_number_theory/rational_turn_character.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_lifts/` (17 crate files; 1 `tests/omega_lifts/` files)

- **Scope summary:** Adjunctive lift/descent licenses (`LiftAdjunction`, `LiftLicense`), cycle lifts, `level_engine`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_lifts/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_lifts/fixtures/level_engine_ladder_golden.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_lifts/src/candidate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/certificate.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/cycle_lift_result.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/cycle_lift_spec.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/level_engine/bind.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/level_engine/checks.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/level_engine/ladder_cert.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/level_engine/ladder_cert/tests.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/level_engine/ladder.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/level_engine/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_lifts/src/level_engine/pyjson.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/level_engine/pyval.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_lifts/src/lift_license.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lifts/src/lift_primitive.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_lifts/lift_integration.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_category_theory/` (173 crate files; 19 `tests/omega_category_theory/` files)

- **Scope summary:** Hierarchical category/adjunction/monad/monoidal/continuation shells + legacy finite records

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_category_theory/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_category_theory/src/abelian/abelian_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/abelian/additivity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/abelian/chain_complex_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/abelian/derived_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/abelian/exact_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/abelian/homological_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/abelian/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/adjoint_functor_theorem.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/adjunction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/coreflective_subcategory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/counit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/galois_connection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/hom_set_adjunction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/reflective_subcategory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/adjunction/unit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/agent_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/arrow.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/bounded_counter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/bridges.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/cat_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category_contract_alignment.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/arrow_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/coslice_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/discrete_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/discrete_fibration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/fibered_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/category/opfibration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/opposite.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/product_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/slice_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/small_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/sum_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/category/terminal_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/cauchy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/coend.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/colimits.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/condensation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/context_reflection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/dagger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/density_matrix_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/eilenberg_moore.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/base_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/enriched_adjunction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/enriched_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/enriched_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/enriched_natural_transformation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/enriched_presheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/weighted_colimit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/enriched/weighted_limit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/family_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_category_builder.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_category_validation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_continuation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_functional_classification.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_functional_dependencies.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_groupoid.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_history_context.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_independence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_joint_carrier.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_joint_dynamics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_moore.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_partial_structure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_path.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_profunctor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_question_family.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_relational.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_report_descent.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_report_query.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_report_repair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_retention_choices.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_section_separation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_self_reference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_simulation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/finite_trace.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/foundations/finite_set.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/foundations/function.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/foundations/hlevel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/foundations/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/foundations/set.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/foundations/truncation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/foundations/universe.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor_composition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/constant_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/copresheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/diagonal_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/equivalence_of_categories.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/essentially_surjective.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/faithful_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/forgetful_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/free_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/full_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/functor_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/hom_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/horizontal_composition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/identity_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/isomorphism_of_categories.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/functor/nat_trans_components.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/natural_transformation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/presheaf.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/representable_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/vertical_composition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/functor/yoneda.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/grothendieck_construction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/higher_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/higher.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/hom_adjunction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/hott_topos_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/kleisli_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/lawvere.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/legacy_adjunction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/legacy_monad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/coend.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/coequalizer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/cokernel_pair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/colimit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/cone.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/coproduct.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/density_comonad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/end.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/equalizer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/initial_object.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/kan_extension.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/kernel_pair.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/limit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/pointwise_kan_extension.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/product.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/pullback.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/pushout.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits_colimits/terminal_object.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/limits.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/mod.rs.legacy` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monad/algebra_for_monad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monad/coalgebra_for_comonad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monad/comonad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monad/distributive_law.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monad/eilenberg_moore.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monad/kleisli_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monad/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/monad/monad_transformer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monad/monad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/braided_monoidal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/cartesian_closed.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/closed_monoidal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/cohomology_in_monoidal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/compact_closed.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/monoidal_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/monoidal_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/rigid_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/symmetric_monoidal_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/symmetric_monoidal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/monoidal/traced_monoidal.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/morphism.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/mssn_functor_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/natural_trans_composition.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/natural_trans.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/nerve.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/operad.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/rewriting.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/simplicial_hott_bridge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/topos_hott_model.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/validation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_category_theory/src/zeta_functor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_category_theory/bounded_counter.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/context_reflection.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_continuation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_fd_decomposition.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_functional_classification.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_history_context.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_independence.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_joint_carrier.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_joint_dynamics.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_nerve.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_path.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_preorder.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_question_family.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_report_query.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_report_repair.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_section_separation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_self_reference.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_simulation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_category_theory/finite_trace.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_homotopy_type_theory/` (24 crate files; 1 `tests/omega_homotopy_type_theory/` files)

- **Scope summary:** Finite HoTT spine (`primitive_difference`, `presentation_difference`, type formers; merged `omega_engine_native_hott`)

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_homotopy_type_theory/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/a_infinity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/contractible_type.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/difference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/empty_type.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/higher_inductive_type.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/hott_contract_alignment.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/identity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/path_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/path.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/pi_type.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/presentation_difference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/primitive_difference.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/quasi_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/sigma_type.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/substitution.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/sum_type.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/tower.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/truncation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/type_formation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/type_universe.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/unit_type.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_homotopy_type_theory/src/univalence_witness.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_homotopy_type_theory/presentation_difference_tests.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_majorana/` (25 crate files; 1 `tests/omega_majorana/` files)

- **Scope summary:** GF(2) Majorana parity diagnostic complexes (`AuthorityEffect: None`, `#![forbid(unsafe_code)]`)

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_majorana/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_majorana/src/braid_action.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/classify.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/complexes.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/dual_observer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/fixtures/classify_residual.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_majorana/src/fixtures/multiqubit_braid_scaling.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_majorana/src/fixtures/pauli_noise_scaling.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_majorana/src/fixtures/sparse_kitaev_scaling.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_majorana/src/fixtures/tetron_lattice_scaling.json` | Crate | Catalog / fixture / documentation asset |
| `omega_engine/crates_rs/omega_majorana/src/gf2_terminalizer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/hard_invariants.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/harmonic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/holonomy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/lggr.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_majorana/src/majorana_fock_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/multiqubit_braid.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/noise_mc.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/packet_wall.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/pauli_noise.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/repair_capacity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/repair_limit.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/sparse_kitaev.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_majorana/src/tetron.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_majorana/majorana_parity_algebra.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_measurement/` (9 crate files; 2 `tests/omega_measurement/` files)

- **Scope summary:** Measurement envelope, access control contracts, exact `QuantityRatio`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_measurement/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_measurement/src/affine_calibration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_measurement/src/documentary_traceability.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_measurement/src/finite_chain_clock.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_measurement/src/finite_response.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_measurement/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_measurement/src/measurement_access.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_measurement/src/measurement_envelope.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_measurement/src/measurement_kernel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_measurement/finite_response.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_measurement/raw_evidence_boundary.rs` | Test/Fixture | Rust integration/parity test |

### 5.3 Additional In-Scope Workspace Crates (9 Crates — 214 Crate Files + 60 Test Files)

#### `omega_engine/crates_rs/omega_finite_probability/` (17 crate files; 6 `tests/omega_finite_probability/` files)

- **Scope summary:** Exact `Fin n`, rational `Simplex`, `StochasticMap`, `MarkovChain`, prime-log `LogForm` entropies, `Majorization`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_finite_probability/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_finite_probability/src/classical_instrument.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/finite_set.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/finite_valuation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/joint_table.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_finite_probability/src/local_deterministic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/log_form.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/majorization.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/marginal_compatibility.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/markov_chain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/paired_tests.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/signed_representation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/simplex.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/stochastic_map.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_finite_probability/src/test_support.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_finite_probability/entropy_form_laws.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_finite_probability/exact_mcnemar_test.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_finite_probability/finite_local_vertices.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_finite_probability/finite_valuation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_finite_probability/markov_chain_laws.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_finite_probability/signed_representation_classification.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_combinatorics/` (9 crate files; 4 `tests/omega_combinatorics/` files)

- **Scope summary:** Budgeted exact permutations, combinations, partitions, Cartesian words, finite geometry, Weyl/MUB configurations

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_combinatorics/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_combinatorics/src/cartesian_words.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_combinatorics/src/color_constraints.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_combinatorics/src/enumeration.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_combinatorics/src/finite_geometry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_combinatorics/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_combinatorics/src/mub_configurations.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_combinatorics/src/partitions.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_combinatorics/src/weyl_systems.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_combinatorics/cartesian_words.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_combinatorics/color_constraints.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_combinatorics/enumeration.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_combinatorics/partitions.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_general_relativity/` (49 crate files; 9 `tests/omega_general_relativity/` files)

- **Scope summary:** Exact rational 4D Regge (`exact_regge`), discrete spacetime/dihedral/Schlafli + `f64`/scaffold GR modules

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_general_relativity/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_general_relativity/src/bi_crossed_product.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/bin/regge_4d.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_general_relativity/src/causal_dynamical_triangulation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/causal_set.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/cayley_menger.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/certified_authority_fence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/certified_dihedral.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/connection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/cosmological_constant.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/curvature_tensor.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/dec_laplacian.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/dihedral_angles.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/dirac_operator_discrete.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/discrete_spacetime.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/einstein_hilbert_action.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/action.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/closure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/connection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/manifold.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/mod.rs` | Crate | Submodule index |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/orientation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/permute.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/refinement.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/simplicity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/exact_regge/sphere.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/field_equation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/gauge_transformation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/hamiltonian_constraint.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/holonomy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/initial_value_formulation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_general_relativity/src/loop_quantum_gravity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/metric_hinge_transport.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/quantum_group_symmetry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/quantum_regge.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/regge_4d.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/regge_action.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/regge_calculus.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/regge_deficit_holonomy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/ricci_curvature.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/scalar_curvature.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/schlafli.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/simplicial_dynamics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/spectral_triple.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/spin_connection.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/spin_foam.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/spinor_field.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_general_relativity/src/tetrad_formalism.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_general_relativity/certified_dihedral.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_general_relativity/finite_physics.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_general_relativity/fixtures/regge_4d_receipt.json` | Test/Fixture | Test fixture / custody artifact |
| `omega_engine/crates_rs/tests/omega_general_relativity/metric_hinge_transport.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_general_relativity/review_regressions.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_general_relativity/test_dec_input_bounds.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_general_relativity/test_regge_4d.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_general_relativity/test_regge_calculus_foundations.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_general_relativity/test_regge_deficit_holonomy.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_fusion_categories/` (12 crate files; 3 `tests/omega_fusion_categories/` files)

- **Scope summary:** Exact fusion rings, pentagon/hexagon, `Braided`, `Modular` S/T, Verlinde, `YangBaxter`, `BraidGroup`, `su2_level`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_fusion_categories/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_fusion_categories/src/braid_group.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/braided.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/catalog.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/fusion_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/fusion_ring.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_fusion_categories/src/modular.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/scalar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/su2_level.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_fusion_categories/src/yang_baxter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_fusion_categories/anyon_models.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_fusion_categories/canonical_matrix_regressions.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_fusion_categories/ising.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_lie_theory/` (20 crate files; 17 `tests/omega_lie_theory/` files)

- **Scope summary:** Exact finite groups, Cayley charts, Clifford, `SU(2)`/`SO(3)`/`SU(N)`, Lorentz boosts, Heisenberg/Weyl, `LieAlgebra`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_lie_theory/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_lie_theory/src/cayley_unitary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/cayley.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/clifford.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/finite_group.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/finite_groupoid_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/finite_order.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/finite_path_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/heisenberg.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_lie_theory/src/lie_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/lorentz.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/pauli_symplectic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/rotation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/scalar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/su_n.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/su2_matrix.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/su2.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/twisted_abelian_algebra.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_lie_theory/src/weyl_operators.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_lie_theory/boost_composition_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/cayley.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/clifford_regression.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/finite_group.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/finite_groupoid_algebra.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/finite_path_algebra.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/heisenberg.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/lie_algebra.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/lorentz_boost_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/lorentz.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/rotation_groups_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/rotation.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/su_n.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/su2.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/twisted_abelian_algebra.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/unitary_generator_admission.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_lie_theory/weyl_intertwiner.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_higher_category_theory/` (20 crate files; 19 `tests/omega_higher_category_theory/` files)

- **Scope summary:** Bicategory pentagon/triangle `coherence`, middle-four `exchange`, `operadic_nerve`, dendroidal sets

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_higher_category_theory/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_higher_category_theory/src/bicategory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/bounded_derived.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/coherence.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/compactly_generated.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/dendroidal_set.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/derived.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/dg_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/double_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/enriched.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/error.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/exchange.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_higher_category_theory/src/model_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/operadic_nerve.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/simplicial_set.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/stable_infinity.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/triangulated.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/two_category.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_higher_category_theory/src/unbounded_derived.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/adversarial_challenge_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/adversarial_stress_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/bicategory_coherence_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/boundary_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/dendroidal_set_mutation_kill_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/dendroidal_set_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/dg_and_derived_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/double_category_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/enriched_category_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/interchange_proptests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/mutation_kill_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/operadic_nerve_mutation_kill_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/operadic_nerve_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/phase2_mutation_kill_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/phase3_hct_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/phase3_mutation_kill_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/soviet_allocation_tests.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/test_higher_cell_projector.rs` | Test/Fixture | Rust integration/parity test |
| `omega_engine/crates_rs/tests/omega_higher_category_theory/triangulated_tests.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_chemistry/` (54 crate files; 1 `tests/omega_chemistry/` files)

- **Scope summary:** Non-certified domain scaffold (`scaffold_not_certified.rs`) + KcsA 3D grid `ion_filter.rs` & unwired `ion_filter_cli.rs`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_chemistry/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_chemistry/src/adsorption.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/amide_docking.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/atom.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/basis_set.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/bond.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/catalysis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/cheminformatics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/chiral_amphetamine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/chirality.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/coboundary.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/crystal_structure.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/density_functional_theory.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/electron_correlation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/element.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/equilibrium.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/force_field.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/formula.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/hamiltonian_chemistry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/hartree_fock.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/ion_filter_cli.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/ion_filter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/knot_theory_molecule.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/lattice.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_chemistry/src/lysine.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/mass_spectrometry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/molecular_dynamics.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/molecular_graph_fingerprint.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/molecule.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/nitrogen.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/nmr_spectroscopy.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/normal_mode_analysis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/orbital.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/periodic_table.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/polymer.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/potato.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/potential_energy_surface.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/quantum_chemistry_chain.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/quantum_chemistry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/reaction_mechanism.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/reaction_network.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/reaction_yield_prediction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/reaction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/relation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/retrosynthesis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/slater_determinant.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/space_group.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/stoichiometry.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/substance.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/surface_science.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/topological_index.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/transition_state.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_chemistry/src/vibrational_mode.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_chemistry/scaffold_not_certified.rs` | Test/Fixture | Rust integration/parity test |

#### `omega_engine/crates_rs/omega_language_census/` (6 crate files; 0 `tests/omega_language_census/` files)

- **Scope summary:** CLI/lib enforcing 4:1 Rust:Python line-ratio budget over `git ls-files`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_language_census/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_language_census/src/census.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_language_census/src/count.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_language_census/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_language_census/src/main.rs` | Crate | CLI binary entrypoint |
| `omega_engine/crates_rs/omega_language_census/src/manifest.rs` | Crate | Crate source module |

#### `omega_engine/crates_rs/omega_search/` (27 crate files; 1 `tests/omega_search/` files)

- **Scope summary:** Content-addressed `SearchTraceStep`, rayon `PhiDescentBeamSearch`, MCTS/SA/GA/CSP, stubbed `beam.rs`

| Path | Kind | Role / Notes |
|---|---|---|
| `omega_engine/crates_rs/omega_search/Cargo.toml` | Crate | Crate manifest and dependencies |
| `omega_engine/crates_rs/omega_search/src/allocation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/beam.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/constraint_satisfaction.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/deterministic_sampling.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/generator_graph_topology.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/generators_upper_triangular_pairs.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/generators_vertex_flip_history.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/genetic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/grammar.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/lib.rs` | Crate | Crate library root and module exports |
| `omega_engine/crates_rs/omega_search/src/metamorphic.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/operators_phi_descent_beam_search.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_catalog.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_kernel.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_anf_synthesis.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_bisimulation.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_curvature.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_distributed_coordinator.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_distributed_worker.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_everett_a20.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_scheduler.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_unsat_ucb1_adapter.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/search_mcts_unsat_ucb1.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/semantic_dag_planner.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/simulated_annealing.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/omega_search/src/topos_search.rs` | Crate | Crate source module |
| `omega_engine/crates_rs/tests/omega_search/allocation.rs` | Test/Fixture | Rust integration/parity test |

### 5.4 Excluded Leaf Domain Scaffolds (3 Crates — 156 Files, Outside M4 Deep Review)

| Crate Directory | Test Guard | Crate File Count | Status |
|---|---|---|---|
| `omega_engine/crates_rs/omega_biology/` | `omega_engine/crates_rs/tests/omega_biology/scaffold_not_certified.rs` | 48 crate + 1 test | Explicitly excluded uncertified leaf scaffold |
| `omega_engine/crates_rs/omega_economics/` | `omega_engine/crates_rs/tests/omega_economics/scaffold_not_certified.rs` | 64 crate + 1 test | Explicitly excluded uncertified leaf scaffold |
| `omega_engine/crates_rs/omega_machine_learning/` | `omega_engine/crates_rs/tests/omega_machine_learning/scaffold_not_certified.rs` | 41 crate + 1 test | Explicitly excluded uncertified leaf scaffold |

