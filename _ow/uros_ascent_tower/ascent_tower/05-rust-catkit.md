# Rust catkit

Read-only review of `omega_engine_v0/src/catkit` (the flattened `omega_engine_v0.0.0/omega_core/src` tree). Cargo was not run. Nothing below is a receipt that this crate builds or that any test passes.

A result has force only on terms between the parties. Terms is not an axiom and not an admission. A receipt records a check. A type plus a test that fails when the stated relation fails is a receipt for that relation. A comment, a status string (`Crystallized`, `Goo`), or a function that returns a fixed bool or a fixed sentence is not a proof. Formal distinction, structural obstruction, an operational specification, and performed witnessing stay separate. No lower bound in this tree states a task, a comparison class, and a cost measure together.

There is no `todo!` and no `unimplemented!` under `catkit`. The `panic!` hits found are test failures or runtime asserts (string mismatch in `MorphismMeta::compose`, degree mismatch on `FockConfig`, negative-input asserts in `single_obstruction`).

The directory is 81 `.rs` files plus `single_obstruction/lawvere_semantics.rs.archive`. `mod.rs` does not declare `descent_base_space.rs` or `discrete_dynamics_bridge.rs`. `grassmann_typed` and `chain_complex_typed` are commented out (`mod.rs` lines 44-45 and 104-105) because they ask for `generic_const_exprs`.

## What the kernel is

`src/lib.rs` exports the directory as `pub mod catkit` (`lib.rs:77`). It does not re-export catkit types. The only crate-root `pub use` in the portion read is `bus::CategoricalBus` (`lib.rs:136`). The same operad file is mounted a second time:

```text
lib.rs:73-74  #[path = "catkit/operad.rs"] pub mod operad;
lib.rs:77     pub mod catkit;   which also contains pub mod operad
```

Two PyO3 helpers call into catkit. `py_build_agent_functor` (`lib.rs:425-427`) builds `AgentFunctor` and `Skill` and reads `MorphismKind`. `py_registry_load`, `py_registry_query`, `py_registry_composable`, `py_registry_gaps`, and `py_registry_report` (`lib.rs:570-640`) call `LambdaRegistry`.

`catkit/mod.rs` is a flat `pub mod` list (112 lines). The part that is a category, rather than a name, is small.

- `FiniteCategory` stores objects, named morphisms, an identity table, and a composition table (`category.rs:25-32`). `compose2` requires `f.tgt == g.src` and returns the morphism named by `(f.name, g.name)` (`category.rs:66-71`). The laws are not in the type. They are functions in `category_laws.rs`. `add_morphism` does not check that the endpoints exist (`category.rs:46-52`).
- There are two unrelated arrow types. `anomalon::Morphism<I, O, F>` is a named function plus a `Term` and an `OmegaVerdict` (`anomalon.rs:414`). `morphism::Morphism<A, B>` is a trait with `apply` and string metadata (`morphism.rs:155-161`). Composition of the second kind asserts that source and target *strings* match (`morphism.rs:105-110`). The Rust type parameters and those strings are different checks.
- `OmegaVerdict` is a total order used as a label (`anomalon.rs:215-250`): Void, Coal, Goo, SovereignParadox, SovereignMirror, Diamond. The comment at `anomalon.rs:213` lists only Void, Coal, Goo, Diamond. `and` (`anomalon.rs:275-287`) is not `Ord::min` on every pair. `imp` (`anomalon.rs:311-317`) is "Diamond if `self <= other`, else `other`". That is a finite labeled chain with extra cases. It is not a subobject classifier.
- `HeytingValue` is a separate three-point order, Bot, Many, Top (`heyting.rs:68-136`). `ContextTruth` is a subset of a finite set of context ids (`heyting.rs:146-151`). `descent_bridge::boundary` matches those two inputs onto `OmegaVerdict` (`descent_bridge.rs:169-191`). The cocycle bit is a field on the bridge. `boundary` does not compute it.
- The descent code that does a discrete calculation is `descent.rs`: a finite cover, intersections, a Cech nerve cached through triple overlaps, union-find Betti numbers (`descent.rs:176`), and a triangle sum of stored cocycle values (`descent.rs:300-318`). Calling that sum a cohomology class overstates it. See below.
- `single_obstruction` does not feed this kernel. It is a side bundle of formulas and constants.

## Constructions with bodies

These procedures do a discrete job, and a test or a caller can fail when that job fails. They are not theorems about Grothendieck topologies, Yang-Mills, or the sign problem.

Finite categories and extensions.

- `poset_category` closes a relation and fills the composition table (`category_laws.rs:33-87`). `check_identity_law`, `check_associativity`, and `check_composition_closure` return `LawViolation` rows (`category_laws.rs:101-216`). Tests include a missing identity (`category_laws.rs:318`), an unclosed composition (`category_laws.rs:332`), and proptest on random poset categories (`category_laws.rs:364`). That receipts those three checks on this representation. It does not receipt every hand-built `FiniteCategory`.
- `left_kan` and `right_kan` (`kan_finite.rs:189`, `kan_finite.rs:309`) compute a finite-set Kan extension. `validate_functor` and `validate_set_valued` check endpoints and composition (`kan_finite.rs:119-174`). `lan_identity_functor_preserves_d` checks sizes on the arrow category (`kan_finite.rs:475-487`). Further tests cover a bad functor map and proptest that identity Lan and Ran preserve sizes (`kan_finite.rs:692-709`).
- `Sieve::closure` adds precomposites until the set stabilizes (`presheaf.rs:97`). A proptest checks idempotence on the two-object arrow (`presheaf.rs:380-386`). That receipts idempotence of this closure, not the sheaf equalizer.
- `yoneda_on_morphism` postcomposes with the identity (`yoneda.rs:39-48`). The positive test clones one morphism and compares it with itself (`yoneda.rs:57-64`). The other test expects a panic when `id_of` is missing (`yoneda.rs:68-86`). Distinct parallel arrows are not separated.

Arrows, monads, adjunctions.

- `anomalon::compose` and `Identity` are function composition. Tests check left and right identity and associativity on `i64` (`anomalon.rs:780-823`), plus the verdict order (`anomalon.rs:930-971`). `verify` is Diamond, Coal, or Goo from whether a stored `u64` matches (tests at `anomalon.rs:859-874`). That is an integrity flag, not an invariant of the function.
- `morphism::compose` has the same kind of test on `i32` and on `String` pipelines (`morphism.rs:362-452`). Metadata composition concatenates ids. Rust type parameters and the `source` / `target` strings can disagree; only the strings are asserted.
- `Adjunction` covers identity, the list free-forget adjunction, and a free-group adjunction (`adjunction.rs:39-181`, `adjunction.rs:221`). Tests check triangle identities. For the free-group monad, proptest checks left identity, right identity, and associativity (`adjunction.rs:412-455`). `EvilAdj` panics in its counit (`adjunction.rs:316-323`). That shows one bad impl can panic. It does not check every `Adjunction`.
- `Functor1` for `Vec` (`functor.rs`), `Monad` for `VecM` (`monad.rs:37-49`), `Free` with `interpret_free` (`free.rs:16-68`), `FreeGroup::mul` with inverse-letter cancellation (`free_group.rs:45`), and `Codensity` / `ListCPS` (`codensity.rs:40-158`) each have tests. `Monoid` for `Vec<T>` and `String` (`monoid.rs:18-38`) and `Group` for `i32` and `i64` (`group.rs:23-32`) are the carriers those tests use. The trait files themselves have no tests.
- `Function::dimap` pre- and post-composes boxed closures (`profunctor.rs:32-45`). Tests check an identity case and one composition case (`profunctor.rs:53-102`).

Region operad, algebra, catalogs.

- `operad::spacelike` is disjointness of `BTreeSet<usize>`. `is_valid` requires each inner set to sit inside the outer set and the inners to be pairwise disjoint (`operad.rs:34-65`). `compose` returns `None` when invalid, otherwise calls a caller-supplied glue (`operad.rs:69-81`). Tests cover overlap and a non-subset (`operad.rs:152-172`). This is a finite colored operad on sets. It is not a Fredenhagen extension.
- `GrassmannMonomial::wedge` returns `None` on a repeated generator and otherwise merges sorted generators, counting swaps (`grassmann.rs:170-201`). Tests include `test_nilpotency`, `test_anticommutativity`, and `test_wedge_overlap_zero` (`grassmann.rs:502-529`).
- `FusionRules::verify_associativity` checks the integer fusion identity on all quadruples of labels (`fusion.rs:138-162`). `ising_category`, `fibonacci_category`, and `z2_category` fill tables (`fusion.rs:362-440`). The check is that sum. Tests exist at `fusion.rs:458`. Their assertion lines were not re-read one by one.
- `StringDiagram::fuse_spiders` adds phases of adjacent same-color spiders and rewires (`zx.rs:108-142`). Other methods delete identity spiders and apply named rewrite steps (`zx.rs:146-385`). Tests start at `zx.rs:422`. A rewrite test receipts that graph step, not completeness of ZX. Assertion bodies past the first tests were not re-read.
- `FreeDsl` is a syntax tree with `flat_map` and `cata` (`dsl_gen.rs:99-192`), plus an arithmetic evaluator. Tests start at `dsl_gen.rs:621`. The monad-law comment at `dsl_gen.rs:135-138` is not the receipt.
- `session::send` and `recv` move an `mpsc` channel and a phantom protocol parameter (`session.rs:106-154`). That encodes an affine protocol. It does not prove absence of deadlock. Tests exist (`session.rs:249`).
- `iterative_drop` drains children onto a `Vec` (`iterative_drop.rs:48-54`). Tests exist (`iterative_drop.rs:179`).
- `SignAccumulator::record_swap` flips `Parity` when both factors are odd (`sign_tracker.rs:86-90`). `SignCompose` is the four-case table (`sign_tracker.rs:41-44`). Tests exist (`sign_tracker.rs:246`).
- `FermionConfig<N>` rejects bits outside `0..N` (test at `fock_compress.rs:1284`). `remove_at` returns a Koszul parity (test at `fock_compress.rs:1303`). `Z2Cocycle::holonomy` is the parity of a caller-supplied cycle; tests expect Even on one triangle and Odd on another (`fock_compress.rs:1426-1446`). `QuotientDifferential::apply` drops faces that `PairingIndex::is_paired` accepts (`fock_compress.rs:1026-1058`). A search of this file found no `d_squared` test. The comment that `d^2 = 0` descends to the quotient (`fock_compress.rs:807-815`) is not a receipt. The same comment sits on the uninhabited trait in `cancellation_differential.rs:807-815`.
- `FockConfig` in `cancellation_differential.rs:85-148` is a second bit-set, with tests for popcount and `remove_mode` (`cancellation_differential.rs:1076-1123`). `CancellationDifferential`, `QuotientComplexBuilder`, and `SectorProjectedDifferential` (`cancellation_differential.rs:817`, `978`, `1043`) have no `impl` in that file.
- `LambdaRegistry::composable_pairs` and `find_gaps` (`registry.rs:382`, `426`) treat composability as equality of source and target strings. `load_all` reads a directory (`registry.rs:235`). This is the catalog `lib.rs` exposes. Tests exist (`registry.rs:598`).
- `MorphismRegistry::find_shortest_path` is BFS on `TypeId` (`morphism_registry.rs:436-511`). Only `compose_path_2` and `compose_path_3` apply a path (`morphism_registry.rs:608-625`). Tests exist (`morphism_registry.rs:704`).
- `python_bridge::ingest_json` (`python_bridge.rs:247-256`) maps JSON tags onto `ObjectKind` (`python_bridge.rs:51-71`). Tests exist (`python_bridge.rs:330`). This records a tagging. It does not typecheck Python.
- `HeytingAlgebra` for `bool` is ordinary Boolean algebra (`heyting.rs:42-57`). For `HeytingValue`, meet, join, and implies are the three-point tables (`heyting.rs:111-135`). Tests check those tables and pointwise meet of `ContextTruth` (`heyting.rs:280-309`).
- `descent_bridge::boundary` is the total match at `descent_bridge.rs:169-191`. Tests exist (`descent_bridge.rs:272`). The match is an operational specification. The obstruction is an input bool.
## Sketches and stubs

Domain sketches: types and some arithmetic. The named law is either unchecked, true by construction, or a different calculation from the comment.

- `descent::DescentData::check_descent_z2` counts triangles whose stored values sum odd (`descent.rs:315-318`). `is_coboundary` is then "the triangle check passed and every stored value is even" (`descent.rs:331`). That is not "equals the coboundary of a 0-cochain". For `CoefficientSystem::Z`, `is_coboundary` is "the sum of all values is 0" (`descent.rs:349-350`). `cohomology_dim` is set to `beta_1` or to 1 when the check fails (`descent.rs:336`, `353`). `CoefficientSystem::Abstract` returns `is_coboundary: false` and copies `beta_1` (`descent.rs:286-296`).
- `gauge_operad::DescentDatum::compute_obstruction` (`gauge_operad.rs:456`) looks up `GaugeGroup::pi1_order`. Order 1 reports descent possible without reading windings (`gauge_operad.rs:459-467`). Order 0 is treated as U(1) and sums windings (`gauge_operad.rs:470-480`). Otherwise the code counts triples whose windings fail a mod-`pi1` sum (`gauge_operad.rs:484-508`). `obstruction_dim` is that count, not the dimension of a computed cohomology group. `dim`, `rank`, and `pi1_order` are tables. Tests exist (`gauge_operad.rs:579`) and can receipt the table and the count. They do not receipt a computed H^2.
- `BVGrading::product` adds ghost numbers and composes parity (`bv_algebra.rs:124-128`). `after_differential` adds 1 and flips parity (`bv_algebra.rs:132-136`). `koszul_consistent` checks that this addition happened (`bv_algebra.rs:301-311`), which holds because that is how `after_differential` is written. `yang_mills_content` and `brst_transformations` are lists of names (`bv_algebra.rs:182`, `383`). `euler_characteristic` alternates over that list (`bv_algebra.rs:283-289`).
- `FermionicChainComplex::euler_characteristic` combines vertex count with even and odd edge counts (`fermionic_complex.rs:124-130`). `graded_betti(1)` xors parities along a cycle basis the caller passed in (`fermionic_complex.rs:147-164`). Homology ranks come from `crate::ascent::cohomological::ChainComplex`, outside this directory. `sign_euler` is `n_vertices - n_edges` (`fermionic_complex.rs:134-136`), a different number.
- `WeightedFermionicComplex::z_free` is the product over stored eigenvalues of `1 + exp(-beta * e)` (`weighted_complex.rs:169-174`). `weighted_euler` is a signed sum of hopping weights (`weighted_complex.rs:179-197`). The file header says the weighted Euler characteristic equals `Z_free`. The two functions are different formulas. Nothing in the portion read sets them equal.
- `WorldlineChainComplex::from_worldlines` enumerates paths on an adjacency list from `FspProblem` (`worldline_complex.rs:23-65`). Boundary matrices start at `worldline_complex.rs:67`. Whether `d^2 = 0` is checked was not re-read. The types sit outside catkit.
- `EtaleSpace::monodromy_along` multiplies stalk signs along a caller-supplied path (`stalks.rs:292-320`). `h1_norm` is 0 if the product is +1 and 1 otherwise (`stalks.rs:348-349`). That is a sign product, not a computed cohomology group.
- `internal_logic` has sieve union, intersection, and a Heyting implication on sets of strings (`internal_logic.rs:78-169`). `ForcingExtension::forcing_true` stores `forces_true: true` and copies the caller `f64` into `magic_gap` (`internal_logic.rs:259-285`). `ToposUniverse::internal_proves` returns false for two hard-coded sentence names when the tear is large, and true for every sentence when the universe is marked classical (`internal_logic.rs:355-369`). `is_independent` then calls `internal_proves` on the string `"Not_" + name` (`internal_logic.rs:373-375`), which is not `HeytingAlgebra::negate`. The comment that forcing cost equals the H^1 norm (`internal_logic.rs:250-251`) is the assignment `magic_gap: h1_norm`.
- `comparison::SpeedupAnalysis::speedup_factor` is `(large_size / small_size) ^ exponent` (`comparison.rs:414-419`). No task, no comparison class of algorithms, no measured cost. `SiteComparator::check_density` and `check_compatibility` (`comparison.rs:137`, `175`) are predicates on a caller-built site. Tests exist (`comparison.rs:445`).
- `chain_complex_typed::verify_d_squared_zero` (`chain_complex_typed.rs:328`) is a matrix check, and `Boundary` is meant to make a second application a different type (`chain_complex_typed.rs:18-29`). The module is not declared. Tests exist (`chain_complex_typed.rs:491`). The body of the matrix check was not re-read past the signature.
- `grassmann_typed` documents move-once generators (`grassmann_typed.rs:20-27`) and has tests (`grassmann_typed.rs:541`). It is not declared. The wedge that is actually in the module list is `grassmann.rs`.
- `HilbertSpace::gram_schmidt`, `verify_completeness`, `partial_trace_b`, `purity`, and `von_neumann_entropy` (`hilbert_space.rs:27-126`) are linear algebra on `nalgebra`. This file has no `#[cfg(test)]`.
- `grothendieck::CoveringMap::verify_local_isomorphism` checks that source morphism names map injectively onto names that exist in the target (`grothendieck.rs:80-107`). `PullbackPresheaf::ob_map` looks up `format!("{}_mapped", c.0)` (`grothendieck.rs:50-54`). No tests. This is not the Grothendieck construction.
- `sheafification::PlusConstruction for DescentBridge` sets `cocycle_trivial = true` and stores the old defect as `magic_gap_injected` (`sheafification.rs:69-100`). The output is trivial because the flag was overwritten. That is not a colimit.
- `first_cut::H1Witness::canonical` sets `crossing_parity: 1` (`first_cut.rs:168-172`). `verify` checks that the field is nonzero (`first_cut.rs:176-179`). The witness is chosen, not calculated.
- `MarkovBlanket::extract` clones `internal_state` (`comonad.rs:73-74`). `duplicate` wraps `self.clone()` (`comonad.rs:79-85`). `extend` applies `f` and copies the old vectors; the comment says a full implementation would update them (`comonad.rs:96-102`). Tests exist (`comonad.rs:116`). The comonad axioms were not seen checked.
- `Skill::compose` returns `None` unless capability ids compare equal (`agent_functor.rs:188-201`). Tests cover the mismatch (`agent_functor.rs:591`). `SelfAuditFunctor::compute_coboundary_norm` counts adjacent tiers whose stored verdicts differ (`agent_functor.rs:674-690`). `agent_parser::parse_all` (`agent_parser.rs:47`) has no tests.
- `DerivedVerdict::decategorify` repeats the `boundary` match (`derived_verdict.rs:146-157`). No tests in that file.
- `FukayaCategory::mu_1` negates each generator sign (`a_infinity.rs:77-89`). `mu_2` errors if Lagrangian names differ, otherwise takes the cartesian product of generators (`a_infinity.rs:95-111`). No A-infinity identity. No tests.
- `execute_torsor_latch` compares three stored strings (`semantic_sheaf.rs:46-71`). No tests.
- `daseinisation` calls a user function once per context (`topos.rs:41-50`). `is_kochen_specker_witness_active` is "some label was Diamond and some was Coal" (`topos.rs:59-73`). `verify_lawvere_fixed_point` iterates a user function at most 15 times (`topos.rs:97-128`). No tests.
- `build_static_manifest` and `parse` (`manifest.rs:556`, `759`) record concepts the headers claim. A query finds that record. It does not show the module does the named thing. Tests exist (`manifest.rs:930`).
- `substrate::graded_modal::Parity::compose` is another Z2 table (`substrate/graded_modal.rs:37`), duplicate of `grassmann::Parity`. `Universe::succ` steps an enum (`substrate/type_system.rs:36-40`). `expressibility` classifies a `MathStructure` of strings (`substrate/expressibility.rs:23-60`). Tests exist in each of the four files. The loop drawn in `substrate/mod.rs:16-19` is not executed.
- `CausalResidue::precedes` is index order in a `Vec` (`poset_genesis.rs:23-29`).
- `MathNotation` (`morphism_dsl.rs:36-39`) prints a chain of `MorphismMeta`. Tests exist (`morphism_dsl.rs:280`). The printer body was not re-read past the header.
- `fractional_pontryagin_class` divides `curvature` squared by `len + 1` and then by 24. The comment says "Dummy calculation" (`string_topology.rs:47-53`).
- `LeanUnivalentEvaluation::mock_sign_problem_defect` fills constants (`lean4_bridge.rs:47-53`). `generates_intuitionistic_subobject` is the negation of the stored `strictly_reflexive` flag (`lean4_bridge.rs:86-88`). No Lean process is started. Tests check the constants (`lean4_bridge.rs:112-128`).
- `map_to_constructor_task` sets `is_possible: true` always (`constructor_thermodynamics.rs:35-50`). No tests.
- `Coboundary` in `causal_set.rs` has one impl, inside the test, whose inconsistency is a standard deviation (`causal_set.rs:42-46`). The assertion is a numeric window (`causal_set.rs:66`).
- `CodeHilbProfunctor::dimap` repeats `profunctor::Function` (`code_hilb_profunctor.rs:41-53`). `build_domain_bridge` copies three integers into a vector and sets entropy to `-t ln t` (`code_hilb_profunctor.rs:79-100`). No tests.

Name-only stubs and constant results.

- `infinity_groupoid::Poset::nerve` returns an empty `Nerve` (`infinity_groupoid.rs:26-28`). `HomotopyGroup::pi_0` ignores its argument and returns norm 0 (`infinity_groupoid.rs:109-114`). `fundamental_group` ignores its argument and returns norm 1 (`infinity_groupoid.rs:116-121`). `CechCohomology::compute` ignores the poset and the sheaf and returns 1, 0.5, or 0 according to the integer `n` (`infinity_groupoid.rs:511-527`). `HomotopyHypothesisVerifier` compares those constants (`infinity_groupoid.rs:562-573`). `compute_homotopy_complexity` returns `1.0 + 0.5` (`infinity_groupoid.rs:319-320`). Comments in the file call pieces of this a stub (`infinity_groupoid.rs:13`). No tests.
- `NonlinearProjection::new` sets `is_affine: false` (`single_obstruction/projection.rs:23-27`). `admits_global_linear_dilation` returns that field (`projection.rs:31-33`).
- `execute_4e_boundary_proof` asserts an arithmetic comparison and returns a fixed string that starts "PROOF OF 4E CEILING" (`single_obstruction/4e_spectral.rs:68-86`). The test checks that the string contains that prefix (`4e_spectral.rs:114-116`).
- `execute_z2_obstruction` returns true for both enum arms (`single_obstruction/discrete_dynamics.rs:44-51`). `evaluate_thermal_bridge` is `0.5` near zero and `0.5 / (beta + 1)` otherwise (`discrete_dynamics.rs:34-39`).
- Every arm of `map_to_diagnostic` sets `initiality_satisfaction: true` (`single_obstruction/universal_coefficient.rs:43-56`). `prove_l1_initiality` returns that field (`universal_coefficient.rs:62-64`).
- `velocity_bound` is a product (`single_obstruction/density_scaling.rs:20-23`). `finite_time_scale_bound` is `time < dist / velocity` (`density_scaling.rs:29-35`). The header claims a strict lower bound on per-bond density (`density_scaling.rs:11-14`). The functions do not name a task, a comparison class, and a cost.
- `execute_isometric_pullback` multiplies its arguments (`single_obstruction/grothendieck_pullback.rs:40`). The comment above says the pullback preserves the norm (`grothendieck_pullback.rs:37`). `verify_unrolled_geometry` sets `is_cyclic = false` and returns true (`grothendieck_pullback.rs:50-54`).
- `marginal_inconsistency` sums its input (`single_obstruction/dsa_theorem.rs:31-36`). `execute_feedforward_decay` evaluates the expression in the comment (`dsa_theorem.rs:50`). `execute_recurrent_maintenance` is `g > gamma / 4` (`dsa_theorem.rs:63-67`). No dynamical system is stepped.
- `compute_l1_rigidity` sums absolute differences of stored `f64`s on caller-supplied edges (`single_obstruction/norm.rs:31-44`). The comment calls the sum the unique faithful diagnostic (`norm.rs:29-30`). Uniqueness is not checked. One edge of difference 1.5 is checked (`norm.rs:62-73`). This is the only SOT file with a real reduction.
- `THE_CORE` is the sentence "You cannot undo looking" plus four enum tags (`zero_computation.rs:34-41`). `interpret_witness` returns one of four fixed sentences (`zero_computation.rs:47-53`).
- `lattice_to_cech` prefixes names with `U_` (`descent_base_space.rs:39-43`). `pullback_obstruction` returns the input or infinity according to vector lengths (`descent_base_space.rs:57-61`). Not in `mod.rs`. No tests.
- `exponential_contraction_discrete` is `n * exp(-rate * step)` (`discrete_dynamics_bridge.rs:28-38`). Not in `mod.rs`. No tests.
- In `lawvere_semantics.rs.archive`, `verify_lawvere_obstruction` returns true for every arm (archive lines 33-37). Not a module.

## What may still be useful

Useful as a checked discrete construction, if a later tree wants a small kernel:

- `FiniteCategory` plus `validate_category`. The receipt is the `LawViolation` list, including the red-team cases. The struct does not enforce the laws. The checker reports them. Keep that split.
- `left_kan` / `right_kan` with `validate_functor`. The identity-functor size checks are the receipt that was read.
- `Sieve::closure` idempotence on the arrow category.
- `anomalon::compose` and `morphism::compose` as two operational specifications of function composition. Do not merge them by name. Do not treat `OmegaVerdict` as a subobject classifier. If the six-point order stays, the four-point comment at `anomalon.rs:213` has to go, or the order has to be cut back. `and` and `imp` should be checked against one definition.
- `HeytingValue` and `ContextTruth` as a three-point value and a finite set of context ids. `boundary` is a lookup on top of those. It is an obstruction only when some other function computes `cocycle_trivial`.
- The list monad, free-group reduction, `Codensity`, `FreeDsl` evaluation, `GrassmannMonomial::wedge`, `FusionRules::verify_associativity`, `Z2Cocycle::holonomy`, and `FermionConfig` bit operations. Each is a calculation with a nearby test. The Fock quotient differential is a face map that skips paired bits. It is not a receipt that `d^2 = 0`.
- `LambdaRegistry` and `MorphismRegistry` as catalogs. The first matches strings and is what `lib.rs` calls. The second matches `TypeId` and can compose two or three arrows.
- `iterative_drop` and `session::send` / `recv` as small Rust patterns. They do not depend on the physics names in their comments.

Useful only after the claim is cut down to the code:

- `check_descent_z2` as a triangle parity check on a stored cochain. Do not call the even-value test a coboundary test unless a 0-cochain is subtracted.
- `compute_obstruction` as a triple counter plus a group table. The sentinel `pi1_order() == 0` for U(1) (`gauge_operad.rs:470`) is easy to misuse.
- `BVGrading::product` and `antibracket_sign` as grading arithmetic. Drop `koszul_consistent`, or make it check something `after_differential` does not already do.
- `norm.rs` as a sum of absolute edge differences on a graph the caller built. Not as uniqueness, and not as a lower bound.
- `hilbert_space.rs` as library linear algebra only after tests exist beside it.
- `chain_complex_typed.rs` only if the unstable feature is an explicit choice. It is not in the module tree today.
- `manifest` as an index of header claims, not as evidence.

Not a lower bound: `DensityScaling`, `DsaTheorem::execute_feedforward_decay`, and `SpeedupAnalysis::speedup_factor`. None names a task, a comparison class, and a measured cost.

## Leave behind

Leave the files whose named theorem is a constant, a returned sentence, or an overwritten flag:

- `infinity_groupoid.rs`. Homotopy groups and the Cech function ignore the poset.
- `single_obstruction` except the edge-sum in `norm.rs`: `projection.rs`, `4e_spectral.rs`, `discrete_dynamics.rs`, `universal_coefficient.rs`, `density_scaling.rs`, `grothendieck_pullback.rs`, `dsa_theorem.rs`, and `lawvere_semantics.rs.archive`.
- `sheafification.rs` as a healing construction. Setting `cocycle_trivial = true` deletes the bit it claims to repair. The cost struct can be kept only as a record of numbers the caller already had.
- `first_cut.rs`. The generator is the constant 1.
- `zero_computation.rs`.
- `descent_base_space.rs` and `discrete_dynamics_bridge.rs`. Undeclared.
- `lean4_bridge.rs`. The values are mocks. There is no Lean exchange.
- `string_topology.rs`. The Pontryagin method is marked dummy, and the code matches the comment.
- `constructor_thermodynamics.rs`. `is_possible` is constantly true.
- `code_hilb_profunctor.rs`. The profunctor operation, if wanted, is already `profunctor::Function`.
- `causal_set.rs`. One trait and a variance assertion.
- `a_infinity.rs` and `semantic_sheaf.rs`, unless a later slice wants sign multiplication or a three-string compare as a toy. They do not implement Fukaya identities or a sheaf.
- The named Yang-Mills field lists, the agent constructor functions at `agent_functor.rs:421` and `481`, and the 4E ceiling string. They are copy, not a checked relation.

Do not treat `SovereignParadox` or `SovereignMirror` as homology. They are extra points in `Ord`.

## Source index

Paths are under `src/catkit/`. Keep: a discrete construction whose check matches it, or an operational procedure `lib.rs` already calls. Adapt: a body whose name or comment is larger than the check. Leave: a constant, a sentence, an undeclared one-liner, or a duplicate of something already kept.

### Keep

- `mod.rs`: the `pub mod` list. Export surface, not a construction.
- `category.rs`: `FiniteCategory::compose2`.
- `category_laws.rs`: `validate_category`.
- `kan_finite.rs`: `left_kan`, `validate_functor`.
- `presheaf.rs`: `Sieve::closure`.
- `anomalon.rs`: `compose`, `OmegaVerdict::imp` (chain operation, not a topos).
- `morphism.rs`: `Morphism::apply`, `MorphismMeta::compose`.
- `adjunction.rs`: `Adjunction`, `free_group_adj`.
- `functor.rs`: `Functor1` for `VecF`.
- `monad.rs`: `VecM`.
- `free.rs`: `interpret_free`.
- `free_group.rs`: `FreeGroup::mul`.
- `monoid.rs`: `Monoid` for `Vec<T>`. No tests in this file. Used by the adjunction tests.
- `group.rs`: `Group` for `i32`. Same caveat.
- `codensity.rs`: `Codensity::bind`.
- `profunctor.rs`: `Function::dimap`.
- `operad.rs`: `is_valid`.
- `heyting.rs`: `HeytingAlgebra` for `HeytingValue`, `ContextTruth`.
- `descent_bridge.rs`: `boundary`. Lookup. The cocycle flag is an input.
- `grassmann.rs`: `GrassmannMonomial::wedge`.
- `fermionic.rs`: `compose_fermionic`.
- `sign_tracker.rs`: `SignAccumulator::record_swap`.
- `fock_compress.rs`: `FermionConfig::remove_at`, `Z2Cocycle::holonomy`. `QuotientDifferential::apply` is in this file and has no `d^2` receipt in the tests searched.
- `fusion.rs`: `FusionRules::verify_associativity`.
- `zx.rs`: `StringDiagram::fuse_spiders`.
- `dsl_gen.rs`: `FreeDsl::flat_map`.
- `session.rs`: `send`.
- `iterative_drop.rs`: `iterative_drop`.
- `morphism_registry.rs`: `find_shortest_path`.
- `registry.rs`: `LambdaRegistry::find_gaps`.
- `python_bridge.rs`: `ingest_json`.

### Adapt

- `yoneda.rs`: `fully_faithful_check`. The positive test does not separate two arrows.
- `descent.rs`: `DescentData::check_descent_z2`. Not a coboundary computation.
- `gauge_operad.rs`: `DescentDatum::compute_obstruction`.
- `bv_algebra.rs`: `BVGrading::product`. `koszul_consistent` restates `after_differential`.
- `fermionic_complex.rs`: `euler_characteristic`. Homology is outside this directory.
- `weighted_complex.rs`: `z_free`. Not the same function as `weighted_euler`.
- `worldline_complex.rs`: `WorldlineChainComplex::from_worldlines`.
- `cancellation_differential.rs`: `FockConfig`. Differential traits have no impl here.
- `stalks.rs`: `EtaleSpace::monodromy_along`.
- `internal_logic.rs`: sieve `implication`. Forcing is a stored bool.
- `comparison.rs`: `SiteComparator::check_density`. `SpeedupAnalysis` is a formula.
- `chain_complex_typed.rs`: `verify_d_squared_zero`. Not declared.
- `grassmann_typed.rs`: move-once generator. Not declared.
- `hilbert_space.rs`: `HilbertSpace::gram_schmidt`. No tests in the file.
- `grothendieck.rs`: `CoveringMap::verify_local_isomorphism`. No tests.
- `comonad.rs`: `MarkovBlanket::extract`. Axioms not seen checked.
- `agent_functor.rs`: `Skill::compose`. String ids. Called from `lib.rs`.
- `agent_parser.rs`: `AgentWiring::parse_all`. No tests.
- `derived_verdict.rs`: `DerivedVerdict::decategorify`. No tests.
- `morphism_dsl.rs`: `MathNotation`. Printer body not fully re-read.
- `manifest.rs`: `build_static_manifest`. Index of claims.
- `substrate/mod.rs`: re-exports only.
- `substrate/type_system.rs`: `Universe::succ`.
- `substrate/effect_system.rs`: `Effect`.
- `substrate/graded_modal.rs`: `Parity::compose`. Duplicates `grassmann::Parity`.
- `substrate/expressibility.rs`: `MathStructure`.
- `poset_genesis.rs`: `CausalResidue::precedes`.
- `topos.rs`: `daseinisation`. No tests.
- `a_infinity.rs`: `FukayaCategory::mu_2`. No tests.
- `semantic_sheaf.rs`: `SemanticFockSpace::execute_torsor_latch`. No tests.
- `single_obstruction/norm.rs`: `CoboundaryNorm::compute_l1_rigidity`. A sum, not a uniqueness proof.
- `single_obstruction/mod.rs`: module list. Keep only together with `norm.rs`.
- `sheafification.rs`: `SheafificationCost` is a record. `apply_plus_functor` overwrites the obstruction flag and should not be reused as a plus construction.

### Leave

- `infinity_groupoid.rs`: `CechCohomology::compute`.
- `single_obstruction/projection.rs`: `NonlinearProjection::admits_global_linear_dilation`.
- `single_obstruction/4e_spectral.rs`: `SpectralSequenceAnalyzer::execute_4e_boundary_proof`.
- `single_obstruction/discrete_dynamics.rs`: `DiscreteDynamics::execute_z2_obstruction`.
- `single_obstruction/universal_coefficient.rs`: `UniversalCoefficientFunctor::prove_l1_initiality`.
- `single_obstruction/density_scaling.rs`: `DensityScaling::velocity_bound`.
- `single_obstruction/grothendieck_pullback.rs`: `GrothendieckConstruction::verify_unrolled_geometry`.
- `single_obstruction/dsa_theorem.rs`: `DsaTheorem::execute_feedforward_decay`.
- `single_obstruction/lawvere_semantics.rs.archive`: `LawvereSemantics::verify_lawvere_obstruction`.
- `zero_computation.rs`: `THE_CORE`.
- `first_cut.rs`: `H1Witness::canonical`.
- `descent_base_space.rs`: `PosetFunctor::lattice_to_cech`. Not in `mod.rs`.
- `discrete_dynamics_bridge.rs`: `DiscreteDynamics::exponential_contraction_discrete`. Not in `mod.rs`.
- `lean4_bridge.rs`: `LeanUnivalentEvaluation::mock_sign_problem_defect`.
- `string_topology.rs`: `fractional_pontryagin_class`.
- `constructor_thermodynamics.rs`: `UniversalHomogenizerFunctor::map_to_constructor_task`.
- `code_hilb_profunctor.rs`: `CodeHilbProfunctor::build_domain_bridge`.
- `causal_set.rs`: `QuantumCausalSet`.

Caveat. Every `.rs` file was opened far enough to name a type or a function. Kernel files were read through their main operations. Test names were checked for `fock_compress`, `kan_finite`, `grassmann`, `presheaf`, `heyting`, `category_laws`, `anomalon`, and `morphism`. Assertion bodies were not re-read line by line in `fusion`, in `zx` past the first tests, in `dsl_gen`, `session`, `registry`, `morphism_registry`, `python_bridge`, `sign_tracker`, `fermionic`, `monad`, `free`, `codensity`, `weighted_complex`, `worldline_complex` past path enumeration, `stalks` past `monodromy_along`, `internal_logic` past `is_independent`, `comparison` past `speedup_factor`, `manifest` past the function list, `bv_algebra` past `koszul_consistent`, `chain_complex_typed` past the `verify_d_squared_zero` signature, `grassmann_typed` past the header, and `morphism_dsl` past `MathNotation`. Homology used by `fermionic_complex` and `worldline_complex` lives in `crate::ascent`, which was outside this read. No build was run, so the commented modules and the double `operad` mount were not checked for a name collision.