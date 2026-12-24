# TFQM aggregate Rust package

The [workspace manifest](../../../../code/rust/Cargo.toml) builds the public `theory_of_finite_qm` library, `finite_cli` and `entropy_cli`. The library restores the five TFQM root modules, the package re-exports for the imported math and physics crates, and the root inventory check. Cargo selects the TFQM package with `-p theory_of_finite_qm`. Its dependency graph shares the [workspace lockfile](../../../../code/rust/Cargo.lock) with the kernels. The shared lock retains all 258 prior Omega registry pins and 137 of the 144 TFQM pins. Seven overlapping dependencies use the Omega versions. Release builds enable the checked overflow arithmetic from the TFQM manifest. The original standalone lockfile matched all 144 registry versions and checksums in the [pinned TFQM lockfile](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/Cargo.lock).

## Finding your way around the Rust import

Start with the [aggregate Cargo manifest](../../../../code/rust/src/tfqm_import/Cargo.toml) for consumers of `theory_of_finite_qm`. Its [library entry point](../../../../code/rust/src/tfqm_import/lib.rs) declares `qm`, `dag_witnesses`, and `fqcd`. It re-exports the [shared matrix types](../../../../code/rust/src/tfqm_import/linear_algebra/Cargo.toml) as `linear_algebra` and the [TFQM carriers and certificates](../../../../code/rust/math/homology/tfqm/mod.rs) as `homology`. A carrier built through `engine_homology::tfqm` can be passed directly to `theory_of_finite_qm::homology`. The existing Engine homology modules remain available at the crate root. The two command-line programs live in [bin](../../../../code/rust/src/tfqm_import/bin). Add each TFQM integration test under [tests](../../../../code/rust/tests) and declare its `[[test]]` target in the aggregate member manifest. The build hook reads the same target list for its contract checks. The [Omega workspace manifest](../../../../code/rust/Cargo.toml) selects the kernel and TFQM packages and owns their common lockfile and build profiles.

At Omega revision `18104e53a`, [tfqm_import](../../../../code/rust/src/tfqm_import) contains 52 package manifests. Of those, 35 live under [engine](../../../../code/rust/src/tfqm_import/engine) and 17 sit beside the root modules. Six package names also occur elsewhere under `code/rust`. The table compares tracked files by relative path and Git blob within each pair of package directories. Tests and fixtures stored outside those directories require a separate check.

| Imported directory | Other directory under `code/rust/src` | Identical files | Changed files at shared paths | Import only | Other only |
| --- | --- | ---: | ---: | ---: | ---: |
| `governance` | `governance` | 21 | 0 | 0 | 0 |
| `auth_incompleteness` | `auth_incompleteness` | 15 | 1 | 0 | 1 |
| `fsp` | `fsp` | 22 | 1 | 1 | 2 |
| `ravera_dfm` | `ravera_dfm` | 2 | 1 | 5 | 1 |
| `tensor_composition` | `tfqm_tensor_composition` | 2 | 1 | 3 | 0 |
| `variety_graph` | `variety_graph` | 1 | 1 | 2 | 0 |

For five of the six pairs, the changed file at the shared path is `Cargo.toml`. Compare their declared targets, build hooks, and fixture paths before consolidating them.

## Pure math crates in the Omega workspace

The folder names under `code/rust/src` omit the `engine_` prefix. Both finite probability packages expose the same nonempty ordinal carrier `FinN` and the same normalized rational mass vector `ProbabilitySimplex`. Homology’s simplices carry vertex sets and face relations. Its directed graph carrier supplies the vertices and named edges used by LGGR path evaluation. The Engine holonomy package lives in `discrete_holonomy`.

| Package | Implementation | Consumers |
| --- | --- | --- |
| `engine_combinatorics` | [Finite enumeration, partitions and finite geometry](../../../../code/rust/math/combinatorics/lib.rs) | Linear algebra, number theory, finite probability, and other TFQM packages |
| `engine_category_theory` | [Finite categories, functors and adjunctions](../../../../code/rust/src/category_theory/src/lib.rs) | Linear algebra, higher category theory, sheaf theory, and other TFQM packages |
| `linear_algebra` | [Exact scalar traits, matrices and linear solves](../../../../code/rust/math/linear_algebra/lib.rs) | Number theory, finite probability, fusion categories, and other Engine packages |
| `engine_number_theory` | [Finite fields, cyclotomic arithmetic and character sums](../../../../code/rust/src/number_theory/src/lib.rs) | Probability, Lie theory, and the [QM question atlas](../../qm_problem_and_proof_atlas.md) |
| `engine_finite_probability` | [Finite distributions, stochastic maps and joint tables](../../../../code/rust/src/finite_probability/foundations/lib.rs) | Quantum physics and the [tensor-composition derivation](../../27_tensor_composition/sources/qm_071_entanglement_as_a_separability_obstruction.md) |
| `engine_fusion_categories` | [Fusion rings, braiding and modular data](../../../../code/rust/src/fusion_categories/src/lib.rs) | Majorana and quantum physics |
| `engine_homotopy_type_theory` | [Homotopy type theory](../../../../code/rust/math/homotopy_type_theory/lib.rs) | Homology, solvers, and WDP |
| `engine_functional` | [Finite functional evaluations](../../../../code/rust/functional/lib.rs) | Solvers, policy, and the [QM question atlas](../../qm_problem_and_proof_atlas.md) |
| `engine_lie_theory` | [Finite groups and Lie algebras](../../../../code/rust/math/lie_theory/lib.rs) | Quantum physics, Majorana, and [17 native integration suites](engine_lie_theory.md) |
| `engine_higher_category_theory` | [Strict 2-categories, bicategories, and coherence checks](../../../../code/rust/math/higher_category_theory/lib.rs) | TFQM aggregate |
| `engine_operad_theory` | [Coloured operads and tree composition](../../../../code/rust/math/operad_theory/lib.rs) | TFQM aggregate and the symbol host runtime |
| `engine_homology` | [Simplicial complexes, boundary maps and homology](../../../../code/rust/math/homology/lib.rs) | Sheaf theory, holonomy, and finite Regge calculus |
| `engine_holonomy` | [Path transport, curvature and connection Laplacians](../../../../code/rust/src/discrete_holonomy/src/lib.rs) | Finite Regge calculus and Engine solvers |
| `engine_sheaf_theory` | [Čech cochains on finite covers](../../../../code/rust/math/sheaf_theory/cech.rs) | TFQM aggregate |
| `tfqm_finite_probability` | [TFQM probability models and operational examples](../../../../code/rust/src/finite_probability/lib.rs) | TFQM aggregate and native replay examples |
| `tfqm_holonomy` | [TFQM discrete connections and cycle pairings](../../../../code/rust/math/holonomy/lib.rs) | TFQM aggregate |
| `tfqm_variety_fisher` | [Exact one-dimensional variety and Fisher identities](../../../../code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs) | [Finite dynamics and action](../../../../atlas/archive/finite_dynamics_and_action/references.md) |
| `tfqm_tensor_composition` | [Tensor products and controlled shifts](../../../../code/rust/sciences/physics/quantum_physics/states/tensor_composition/lib.rs) | [Tensor calibration tests](../../../../code/rust/sciences/physics/quantum_physics/states/tensor_composition/tests/witnesses.rs) |
| `tfqm_variety_graph` | [Exact finite graph variety](../../../../code/rust/variety_fisher/lib.rs) | Graph variety calculations and native tests |
| `tfqm_genesis_tm` | [Semi-Thue rewriting and bounded machine simulation](../../../../code/rust/genesis_tm/genesis_tm.rs) | The WDP public module and [two-state machine census](../../../../code/rust/tests/tfqm_genesis_tm/census.rs) |
| `tfqm_chsh_norm_admission` | [Exact finite CHSH witnesses](../../../../code/rust/sciences/physics/quantum_physics/foundations/chsh_norm_admission/lib.rs) | [CHSH comparison of three norm geometries](chsh_norm_geometry.md) |
| `tfqm_local_green_global_red_lggr` | [Finite path-kernel composition and diagnostics](../../../../code/rust/lggr/evaluation/lib.rs) | TFQM aggregate |
| `tfqm_gleason_checks` | [Exact rational Gleason checks and source audit](../../../../code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs) | [Finite model](../../evidence/lean_receipts/gleason_finite_model_receipt.json), [continuum shadow](../../evidence/lean_receipts/gleason_continuum_shadow_receipt.json), [continuum development](../../evidence/lean_receipts/gleason_continuum_development_receipt.json), and [continuum spine](../../evidence/lean_receipts/continuum_derivation_spine_receipt.json) receipts |

These packages are direct members of the [Omega Rust workspace](../../../../code/rust/Cargo.toml). The aggregate and homology crate share the [TFQM-specific linear algebra module](../../../../code/rust/math/algebraic_fields/mod.rs). Run a package’s native unit tests with `cargo test --offline --locked --jobs 1 --manifest-path code/rust/Cargo.toml -p PACKAGE`, substituting a name from the table. The [TFQM claim ledger](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#tfqm-edition) keeps the paths recorded in the source material as link labels and resolves those links to the current implementations.

The first relocation carried 182 tracked files. The two manifests enable their native test targets. The only implementation change was in the [MUB bundle constructor](../../../../code/rust/math/combinatorics/mub_configurations.rs). A qubit bundle has just one phase point, so pairwise commutativity alone accepts an out-of-range singleton. The constructor now checks each coordinate against the dimension. It also checks the supported dimension before computing the bundle bound. Both regression cases failed against the imported implementation. After the repair, all 16 combinatorics tests and 626 category-theory tests passed.

The next five moves carried 174 tracked files. Every file except the five Cargo manifests retained its Git blob. Their native unit tests passed on Windows with one offline Cargo job: 627 in linear algebra, 266 in number theory, 140 in finite probability, 54 in fusion categories, and 70 in homotopy type theory. Finite probability and number theory still depend on the imported `engine_kernel` for interval arithmetic. Cargo also lists that local dependency as a workspace member.

Functional analysis carries the original three JSON test vectors in its [fixture directory](../../../../code/rust/functional/tests/fixtures). All 247 unit tests passed. Lie theory passed 39 unit tests and 180 integration cases across its 17 suites. Higher category theory passed 20 unit tests and operad theory passed 77 with default features. All 65 entries in the [question registry](../../../../code/rust/src/tfqm_import/qm/textbook_problems.rs) resolve to files containing the named Rust and Lean symbols.

The [sheaf crate](../../../../code/rust/math/sheaf_theory/cech.rs) computes a basis for scalar Čech degree-zero cohomology on the nerve of a finite cover. Each basis cochain is the indicator of one connected component of the overlap graph. On an overlap the coboundary is the difference of the two assigned values, so a closed assignment is constant throughout each component. The separate `compute_cech_h0` API constructs a single constant assignment. The degree-two test uses a nonempty triple intersection and checks both cancellation and the residual from changing one edge.

The probability tests read the pinned TFQM candidates for [tomography](../../evidence/results/FQ-GAP-TENSOR-UNIQUENESS/runs/20261021T174216Z_operational_tomography/p1/candidate.json), [filters](../../evidence/results/FQ-GAP-TENSOR-UNIQUENESS/runs/20261021T185210Z_filter_family/candidate.json), and [operational independence](../../evidence/results/FQ-GAP-TENSOR-UNIQUENESS/runs/20261021T202420Z_operational_independence/candidate.json). The variety tests compare their results with the [recorded table](../../evidence/least_action/variety_fisher_engine/table_output.txt) and [mutation receipt](../../evidence/least_action/variety_fisher_engine/mutation_receipt.json). All five files retain the Git blobs at TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`.

Across these six packages the native Rust suites passed 1,114 tests. The default variety suite skipped its two explicitly ignored long-running checks. All 46 finite-probability example targets passed `cargo check --examples`. During the homology build the Engine contracts dependency reported 262 unreconciled projections and skipped its binding audit because the upstream Engine workspace manifest was absent.

Tensor composition and variety graph now use the original Omega workspace package directories. Both implementations and the tensor witness tests matched byte-for-byte. Their build hooks and source companions were carried over from the import. The tensor contract cites the [historical mutation receipt](../../evidence/tensor_composition/mutation_receipt.json) from TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`.

Together with finite rewriting, CHSH, and the TFQM path-kernel package, these five packages passed 138 native tests. One variety-graph test is marked ignored. The separate census passed for all 6,561 two-state, two-symbol transition tables. The rewriting source has five unassessed review gates in its existing score record.

The Gleason checker reads 19 Lean sources from the checkout. Its three [archived build inputs](gleason_build_inputs/) identify the TFQM project that produced the recorded expectation. Together the 22 file hashes match the [audit inventory](../../evidence/lean_receipts/gleason_lean_audit.json). With contract checks enforced, all 89 Rust tests passed, including the normally ignored byte comparison of that inventory. The CLI matched each of the four recorded receipts with `cargo run --offline --locked --jobs 1 --manifest-path code/rust/Cargo.toml -p tfqm_gleason_checks --bin gleason-checks -- all --check`. This replay uses exact arithmetic and reads source text. The compiler evidence remains the archived Lean run. Live audit commands hash the active Lake project. The historical byte comparison reconstructs the original TFQM project in a temporary directory using the archived Lake files and the 19 module sources.

### What remains in the import

The first 23 package moves brought 1,104 tracked files directly under `code/rust/src`. Compared with the original Omega import at `18104e53a`, 1,063 are byte-identical. The changes are in 23 Cargo manifests, eleven Rust sources and seven contract score records. External tests and receipts are listed above.

The [quantum physics package](../../../../code/rust/runtime/pipelines/Cargo.toml) is the 24th original package moved directly under `code/rust/src`. Its Cargo name is `engine_quantum_physics`. Its `emit_pfp_workpads` binary accepts `--out-dir DIRECTORY` and defaults to the original [five workpad fixtures](../../../../code/rust/src/tfqm_import/engine/tests/engine_quantum_physics/fixtures/pfp_workpads). The other 28 original packages are grouped below by the work their public entry points perform. Names in the table are directory names relative to [the import](../../../../code/rust/src/tfqm_import) or its [engine directory](../../../../code/rust/src/tfqm_import/engine).

| Packages still in the import | Reason to keep them together |
| --- | --- |
| `mub` | The [library](../../../../code/rust/src/tfqm_import/mub/lib.rs) exposes exact basis calculations alongside a [campaign runner](../../../../code/rust/src/tfqm_import/mub/deep_run/mod.rs) and a [runtime adapter](../../../../code/rust/src/tfqm_import/mub/runtime_adapter.rs) that binds evidence to Engine policy and state. Extracting the exact basis calculations separately would preserve the aggregate API and the existing [fixture replay](mub_fixture_register.md). |
| `engine_kernel`, `engine_solvers`, `engine_local_green_global_red_lggr`, `engine_wdp`, `wdp` | These mix reusable mathematics with observer identity and resource limits, solver and certificate routing, the Engine path-kernel host overlay, or WDP instrument and evidence adapters. The standalone [TFQM path-kernel package](../../../../code/rust/lggr/evaluation/lib.rs) already has its own home. |
| `engine_general_relativity`, `engine_majorana`, `engine_measurement`, `fsp`, `ravera_dfm` | Their public models concern spacetime, parity schedules, quantum dynamics and instruments, calibration, the fermion sign problem, or the dressing-field dossier. |
| `constants`, `engine_lifts`, `engine_types`, `engine_wire_primitives` | These supply numerical tolerances, lift licenses, shared packet types, and the Engine's operational primitives. |
| `engine_contracts`, `engine_certifiers`, `engine_policy`, `engine_pipelines`, `engine_state`, `engine_replay`, `engine_runtime`, `engine_symbol_host_runtime`, `engine_prompt_evolution` | These implement contracts, certification, policy, state transitions, execution, replay, or prompt processing. |
| `auth_incompleteness`, `governance`, `least_action_replay`, `three_role_gate` | These check authorization records, enforce source contracts, replay a research programme, or check participant roles. |

The locked Omega and TFQM manifests both resolve offline. All 171 destination blobs in the [question atlas source map](question_atlas_sources.rust-workspace.json) match. The four document digests were in the removed TFQM Atlas source map, Git blob `64a37a2f97c8045b04cb56b0f9517d4249482ca9`. The [derivation DAG](../../../derivation_dag.json) contains no paths into the 23 former package directories.

### Next moves

For a future MUB split, start with [`transition_scaling_holds`](../../../../code/rust/math/mub/src/mub6_normalized_triples.rs). It checks that both six-column matrices are orthonormal and that every squared overlap equals (1/6) in the 24th cyclotomic field. Its [existing tests](../../../../code/rust/tests/mub/test_target_3_normalized_triples.rs) include the standard and Fourier bases, a basis paired with itself, and a rotation that preserves only some of the required overlaps. Those inputs give a way to check an extraction while retaining the current public function.

The [inquiry-boundary package](../../../../code/rust/src/cognitive_warfare/Cargo.toml) now belongs to the Omega Rust workspace. Its [relocation record](../../cw_migration/PROGRESS.md#rust-workspace-relocation) covers target and lockfile comparisons, CI gates, and historical evidence.

## Reproduce

From the Omega repository root, run the full root suite and the two programs.

```text
cargo test --offline --locked --jobs 1 --manifest-path code/rust/Cargo.toml -p theory_of_finite_qm -p engine_homology -p tfqm_linear_algebra -p engine_quantum_physics -- --test-threads=1
cargo run --offline --locked --jobs 1 --manifest-path code/rust/Cargo.toml -p theory_of_finite_qm --bin finite_cli
cargo run --offline --locked --jobs 1 --manifest-path code/rust/Cargo.toml -p theory_of_finite_qm --bin entropy_cli
```

The four packages passed 2,532 tests after integration, including 15 documentation tests. The standalone engine, tensor-entanglement, and Majorana harnesses passed another 56. Running `emit_pfp_workpads` outside the repository reproduced all five committed JSON fixtures byte for byte.

Before the homology and quantum physics integration, the consolidated package passed 1,296 tests with zero ignored, including its 49 integration targets and documentation examples. Both CLI programs also ran from outside the repository.

The original standalone suite passed 1272 tests with 0 ignored. It exercised the library, both binary targets, all 44 original top-level integration targets, the additional MUB normalized-triples target and the library documentation examples. The suite ran from an export of the proposed sources on the question-atlas revision `cfa7cb2`. The migration checked 2279 local compiler inputs and manifests against the proposed tree. It ran zero Lean builds.

The default finite CLI reports `SCOPED_RESULTS_WITH_OPEN_OBLIGATIONS`. The primitive-difference target reports its identity, antisymmetry and cocycle checks. The QM122 target returns 66 claims. An unknown target exits with status 2. The entropy CLI reports eight matched systems and the same receipt fingerprint as the [pinned input](../../../../code/rust/sciences/physics/quantum_physics/data/c750_b01_parity_receipt.json).

## Source and evidence

- The DAG witness implementation and both CLI sources retain their TFQM bytes. The aggregate library re-exports the shared homology and linear algebra modules. The [question atlas](question_atlas.md) supplies the 65 questions and their local symbol bindings.
- The integration harness now finds the Omega root from its Cargo package. The MUB reader and its normalized-triples test use the relocated fixture and implementation. WDP's compiled-source report retains its historical keys and fingerprints the active workspace lockfile for the workspace lock entry. All six hashes returned by the compiled WDP library matched the corresponding proposed files.
- The [build hook](../../../../code/rust/build.rs) checks the TFQM package sources, the shared linear algebra and homology sources, the build script and the member’s registered external tests in [tests](../../../../code/rust/tests). The contract checker reported 390 failures out of 427 sources in warning mode. The new matrix package entry point and provider adapter lack companion score records, as do the two ready-queue tests brought forward from main. The original standalone run used the contract checker's default warning mode. Its root summaries were `contract governance: checked 45: 0 pass, 0 grandfathered, 0 boilerplate, 45 failed` and `contract governance: checked 373: 0 pass, 0 grandfathered, 0 boilerplate, 373 failed`. Those findings remain open. The copied source contracts record the pinned TFQM artifacts. The SHA-256 recorded in the historical Cargo contract differs from the digest of the pinned manifest. The archived build-hook and normalized-triples contracts match their original source blobs.

The [Stage 08 readout tests](stage_08_readout_laws.md) exercise the aggregate library on the original sector and transition-law examples.
