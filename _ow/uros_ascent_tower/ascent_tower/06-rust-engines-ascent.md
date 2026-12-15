# Rust engines and ascent

Reviewed tree only: `_ow/omega_epistemic/omega_engine_v0/src`, the flattened copy of `omega_engine_v0.0.0/omega_core/src`. Scope was `engines/` (51 `.rs` files), `ascent/` (13 `.rs` files), and `quantum.rs`, `bus.rs`, `config.rs` for wiring. This review did not run `cargo`, did not compile the crate, and did not treat a passing test name as a passing test. Line citations are from the files as read. YAML headers that say `status: Goo` or `Diamond` are labels, not receipts.

A result here has force only on terms between the parties. Terms are not an axiom and not an admission. A receipt is a record that a stated check was run. Formal distinction, structural obstruction, an operational specification, and performed witnessing stay separate. A physics name counts only when a function states a finite check. A lower bound needs a task, a comparison class, and a cost. None of the files below state all three for a complexity lower bound.

## What these modules are

There is no `engines/mod.rs`. `src/lib.rs` mounts most engine files at the crate root with `#[path = "engines/....rs"]`. `ascent/mod.rs` is a real module and declares the twelve level files plus itself. The shared ascent object is `FspProblem` (`n_sites`, `adjacency`, optional `edge_signs`, a name, optional symmetry) and `FspClassification` (`SignFree`, `Classified { betti_1, sign_sectors, stoquastic_sectors }`, `SectorStoquastic`). `omniversal_ascent` walks Meta-11 through Meta-20 and returns `AscentResult`.

`bus.rs` is a type-keyed subscribe/publish map (`CategoricalBus`). `lib.rs::scan` logs a bus event and the comment says dispatch can be added later. The bus does not call engines. `config.rs` deserializes `omega_engine.yaml` into character, pipeline, SBE, curator, fitness, and storage knobs. It does not construct an engine. `sbe_process` does not read `SbeConfig`; its cuts are the literals `coherence >= 0.1` and `entropy_bits <= 5.0`. `quantum.rs` is a separate `nalgebra` density matrix for embedding entropy. `engines/sbe.rs` has its own `DensityMatrix`. They are not the same type and neither one wires the other engines.

Nine engine files are not mounted in `lib.rs`: `acset.rs`, `cptp_proof_engine.rs`, `dsl_architect.rs`, `hott_kernel_v3.rs`, `omega_engine.rs`, `omniversal.rs`, `optic.rs`, `spectral.rs`, `thermodynamics.rs`. `omniversal.rs` names `crate::spectral` and `crate::thermodynamics`, which this `lib.rs` does not declare. That is a source mismatch, not a compile result.

The Python entry `anomalon_core` registers a subset: `sbe_process`, Lefschetz thimble functions, `fermionic_magic_gap`, the sign-problem latch, K15 `fuse`, homotopy and Kan entry points, `pdac_assess`, `autopoietic_synthesize`, the Lean bridge, and the partition engine. Most engine modules exist only as Rust modules.

`todo!` and `unimplemented!` do not appear as live engine bodies. The only `todo!` is text that `autopoietic_synthesis.rs` writes into a generated stub. `kan.rs` panics in the codensity bind. `acset.rs` `limit` and `migrate` return an empty `Acset`. `engines/omega_engine.rs` says it is a stub and then matches keywords.

## Mechanisms with a check

These functions return a finite object and, where noted, have an in-file test module. The test module was not executed.

Graph cycle rank, same formula in several files. Task: dimension of the cycle space of a finite undirected graph. Comparison class: graphs with the same vertex count, edge count, and component count. Cost of the procedure: union-find or a search over vertices and edges. That is an exact count for that class, not a complexity lower bound.

- `engines/sign_problem.rs` `LatticeComplex::compute_betti_one` (line 76): `|E| - |V| + components`, with union by rank. Tests name the empty graph, a periodic chain, a tree (`0`), one cycle (`1`), two triangles (`2`), and `K4` (`3`). `compute_sign_problem_betti` only builds a random worldline and returns that integer. The random edges are not a check of a fixed instance.
- `engines/reactor.rs` `FermionHamiltonian::betti_1` (line 663) is the same count on the hopping graph. `h1_z2_class` (line 580) is BFS 2-coloring. A same-color adjacency returns `NonBipartite` plus `odd_cycle_witness`. `try_bipartite_coloring` is that result. Tests exist from line 1889. The comments that call class 0 "solvable" and class 1 "intrinsic" are not the return value.
- `engines/coend_sign.rs` `h1_gf2` (line 508) and `compute_h1_gf2` run GF(2) elimination and return rank data. Tests assert a tree has `H1 = 0`, a triangle `1`, a square `1`, `K4` `3`. `analyze_coend_obstruction` (line 429) then sets `is_stoquastic` when `h1_dimension == 0` or no kernel vector has odd sign sum. The rank is the check. The stoquastic flag is a rule on top of it. `permutation_sign` and `stabilizer_entropy` are separate finite functions.
- `ascent/cohomological.rs` `betti_1_from_graph` (line 392) is the Euler count again, with union-find `connected_components`. `ChainComplex::from_graph` builds a boundary matrix, but `verify_boundary_squared_zero` (line 288) returns `true` and does not multiply matrices. Do not treat that method as a receipt that `d^2 = 0`.
- `engines/cech_cohomology.rs` models a nerve as a graph and uses the same Betti count. The file says the Python sheaf code is authoritative and this Rust file is a simplification. `z2_index_of_cycle` (line 326) is the parity of supplied edge labels, mod 2. Default construction uses the complete graph, so three or more vertices have cycles by construction.
- `engines/magic_gap.rs` `Z2WorldlineGraph::frustration_analysis` (line 581) walks fundamental cycles of a spanning tree and multiplies stored signs. `compute_frustration` and the lattice builders (`frustration_square`, `frustration_honeycomb`, and the others) feed that function. `predicted_avg_sign = (1 - 2 * fraction) ^ beta_1` is a formula of those two integers, not a sampled average sign.
- `ascent/orbit_reduction.rs` `compute_orbit_reduction` (line 444), for `beta_1 <= 20` and a non-empty generator list, enumerates orbits of the induced GF(2) action. `gf2_rank` is ordinary elimination. Tests cover chain, ring, square, honeycomb, and `gf2_rank`. `burnside_estimate` for `symmetry_order > 5000` averages fixed points of generators only and divides by the claimed group order. The comment calls this a biased lower bound. It does not state a comparison class of group elements, and it is not the Burnside average over the group. Do not reuse that branch as a bound.


Sign-problem latch, operational specification, not a proof of the cited papers. `sign_problem_solve` (line 297) branches on: all two-body couplings negative; `LatticeHint` half-filling and nearest-neighbor plus bipartite; non-bipartite and interacting; cocycle parity on bipartite free fermions via `is_cocycle_frustrated`; bipartite and `betti_1 == 0`; bipartite and `betti_1 >= 1`; remaining two-body; remaining non-bipartite; else `Unknown`. Each hit sets `confidence: 1.0` except the fallback. The program string (`marshall_sign(B=...)`, `hs_decoupling_density`) is a label. The function does not apply the unitary or sample a weight. Tests start at line 421. `sign_problem_rules` is a catalog of the same seven strings. The reactor is not called.

Small linear algebra and numeric checks, each limited to the matrix or list it is given:

- `engines/fermion_engine.rs` `wick_check` (line 51) and `fermionic_magic_gap` (line 69): absolute gap between a supplied 4-point value and the Wick pairing of supplied 2-point values, tolerance default `1e-9`. Gaussian means "within tolerance of this input," not "the Hamiltonian is free."
- `engines/magic_gap.rs` `compute_qubit_se` (line 339), `compute_qudit_se`, `compute_magic_gap_422` (line 356): stabilizer entropy of a length-4 amplitude list, embedded by `embed_422`, gap = extrinsic minus intrinsic. `analytical_avg_se` dispatches two closed forms. This is not the ascent magic-gap gate and not the Wick gap.
- `engines/lefschetz_thimble.rs`: Newton search `find_critical_points`, flow `trace_thimbles`, `lefschetz_deform`, Hubbard variants, `compute_intersection_numbers_hubbard`. The file header says intersection numbers are not `2^{beta_1}`, and records a 4-site ring with `beta_1 = 1` and 4 complex saddles. That distinction is in the comment. The functions are numerical. Tests start at line 1286.
- `engines/majorana_transform.rs`: Jordan-Wigner and Bravyi-Kitaev matrices, `bogoliubov_minimize_magic`, `compare_transforms`. Tests at line 594.
- `engines/categorical_z.rs`: Jacobi-style eigenvalues, `compute_pfaffian`, `IndexInvariants::compute`, sector pushforward. `run_categorical_z_analysis` (line 877) prints four built-in Hamiltonians (chain-4, ring-4, Hubbard chain-2, triangle) and a `U/t` table. There is no `#[cfg(test)]` module. The arithmetic is real on those sizes. The printout is not a receipt stored in the tree.
- `engines/cptp_proof_engine.rs` `batch_verify_cptp_monotonicity` and `compute_h1_norm`: Jacobi eigenvalues on small Hermitian blocks, product unitary channels, an `H1` number from flat arrays. Tests at line 602. The file is not mounted, so those tests are not part of the crate as `lib.rs` is written.
- `engines/sbe.rs` `DensityMatrix`: purity, von Neumann entropy, `l1_coherence`, partial trace, Bloch vector, `is_valid`. `text_to_density_matrix` builds a 28 by 28 bigram Gram matrix and normalizes the trace. `sbe_process` classifies that matrix with fixed cuts. The matrix algebra is a finite check of the bigram matrix. The words "symmetry group" and "gravitational anomaly" are labels on `expected_dim != 28`.
- `quantum.rs` `DensityMatrix::von_neumann_entropy` and `purity`: eigenvalue entropy of an outer-product mixture. Finite for the vectors passed in. Not connected to the engines.
- `engines/operator_algebra.rs`: `hermitian_conjugate`, `commutator`, and similar `nalgebra` wrappers. Tests at line 122.
- `engines/spin_systems.rs`: explicit Pauli matrices. Tests at line 170.
- `engines/spectral_sequence.rs` `build_d0_and_run`: integer chain pages, `E_{r+1}` as homology of a sparse differential. Tests at line 574. This is a page machine for the chains it is given, not a spectral sequence of a named space.
- `engines/zx_calculus.rs` `diagnose_sign_problem` (line 445): builds spiders from matrix elements, fuses, counts Hopf pairs and "commutable" signs, and sets `irreducible` by subtraction. Tests at line 587. The count is a diagram statistic.
- `engines/py_partition.rs` `FermionicPartitionEngine::compute` (line 106): sums `sign * weight` over a caller-supplied list and records a sign trace. Empty input returns zeros. It does not enumerate configurations.
- `engines/causal_set.rs`: `myrheim_meyer_dimension`, `benincasa_dowker_action`, `sprinkle_minkowski`, `manifold_likeness_test`. Tests from line 1000 cover order, sprinkle size, and a manifold-versus-noise split on the sprinkled poset. The continuum claim is the name of the test, not a theorem.
- `engines/born_rule_engine.rs`: composes `DecoherenceFunctional` and `CechCohomology`. `BornRuleResult` holds probabilities, an `h1_dimension`, a classical score, a third-order interference number, and `z2_sign_problem`. Tests from line 209. `is_classical` means the nerve Betti number is zero.
- `engines/efe.rs`: categorical distributions, `kl_divergence`, expected free energy as risk plus ambiguity, `majorana_policy`. Tests at line 445. The check is the KL arithmetic on the tables passed in.
- `engines/dirichlet.rs` `DirichletPrior::expected_probs` (line 125) and `variance` (line 131) are the Dirichlet mean and variance. `update_hebbian` (line 174) adds `learning_rate * clamp(delta, 0, delta_max)` after a decay. That is not an integer conjugate count. The header says the update is exact Bayesian conjugacy. The code is a scored increment. Tests at line 460. This file is not a Dirichlet L-function, a character, or a Dirichlet series.
- `engines/reactor.rs` `Reactor::run` (line 951): Thompson-samples a local Dirichlet vector over transform kinds, builds an explicit JW matrix, records every step in `trajectory` (index, delta, alpha snapshot, stoquastic bit). Termination is `is_stoquastic` and magic below `negative_threshold`. The trajectory is a residue of attempts, including steps that did not improve the score. Hilbert dimension is `2^{n_modes}` inside `build_ham_full`, so the check is only as large as that matrix.
- `engines/habit_crystallizer.rs` `Crystallizer::observe` (line 175): hashes of input and output. Matching output increments `consecutive_hits`. A different output resets the counter (`Diverged`) and does not keep the previous output. `mark_hardened` refuses unless the threshold is met. `export_hardened` returns pairs `(input_hash, output_hash)` for successes only. Tests at line 396. Failed traces are not a residue.
- `engines/hamiltonian_functor.rs` `lift`: adjacency and hopping signs into a `DescentBridge`. The finite part is the edge list. The verdict type lives in `catkit`, outside this review's engine bodies.
- `engines/hott_kernel.rs` `encode` (line 302), `decode` (line 313), `verify_encode_decode_roundtrip` (line 323): winding of a tagged path tree at a constant base point. `Refl` adds 0, `Loop` adds 1, `Inv` of loop subtracts 1, `Concat` sums. The check is `encode(decode(n)) == n` for this tree. It is not a proof that `pi_1(S^1) = Z` in a type theory. `hott_kernel_v3.rs` repeats the API with `i32` and is not mounted.
- `ascent/hott.rs` `fsp_classify` and `ClassifyingSpaceZ2::count_maps`: `sign_sectors = 1 << betti_1.min(63)`. `count_stoquastic_sectors` returns `0` whenever `betti_1 > 0` (line 127). The tower therefore never reports the odd-sector case that `sign_problem_solve` reports. Tests exist from line 300.
- `engines/probabilistic_theory.rs` `interference_metric_classical`, `interference_metric_quantum`, `interference_metric_born`: numeric gaps on supplied histories. Tests at line 365.
- `engines/pdac_network_breach.rs` `compute_mfas` (line 222): greedy feedback-arc deletion, remove the lightest edge of a found cycle until the digraph is acyclic. The function states that exact MFAS is NP-hard and that this is a heuristic. The graph is `build_pdac_tme_graph`, a fixed node list. The check is "this digraph's greedy arc set," not a medical result. Tests at line 406.
- `engines/thermodynamic_gate.rs` `ThermodynamicGate::evaluate` compares a scored utility to a tier cost table. `kolmogorov_proxy` is a compression ratio. Tests at lines 353 and 524. `engines/thermodynamics.rs` `calculate_kolmogorov_proxy` is `|zlib(utf8(s))| / |utf8(s)|` and is not mounted. Task if reused: compress this string. Comparison class: zlib. Cost: compressed length over raw length. That is not Kolmogorov complexity and not a lower bound.
- `bus.rs` `CategoricalBus::publish`: handlers for one `TypeId`, first error stops the chain. Three `tokio` tests. This is the only wiring file with a check of its own behavior.
- `engines/acset.rs` `set_subpart`: rejects an unknown relation and a target index past the codomain count. `limit` and `migrate` ignore the query and return an empty `Acset`. Not mounted. No tests.

`engines/autopoietic_synthesis.rs` `run_synthesis_cycle` (line 629) parses a registry, lists missing source/target pairs, scores a weighted site, and stores each gap as a `SynthesisTarget`. `VerificationGate::verify` calls `lean4_check_invariant`, which string-searches six hard-coded `.lean` paths for `theorem {name}` or `def {name}` and rejects the file if the whole file contains `sorry`. Unverified targets stay on the plan (`unverified_count`) and are omitted from `registry_patch_jsonl`. `registry_patch_jsonl_all` keeps them. The generated Rust contains `todo!`. The residue is a gap list plus a stub, not a failed execution trace, and the "proof" is a substring search.

## Named sketches

Physics names with a formula or a flag, and no finite check of the named object:

- `ascent/magic_gap_gate.rs` `Meta14::lift`: if the sign sheaf is trivial, `MagicGapMeasure::gaussian()` (`m_gap = 0`); otherwise a positive gap. `LefschetzThimbleStructure::from_cohomology` sets interference to `1.0` or `0.1 * betti_1`, and holonomy to `0` or `pi`. No state vector is read. This is not `compute_magic_gap_422` and not `fermionic_magic_gap`.
- `engines/symmetry_breaking.rs` `analyze`: entropy of a feature vector versus a context vector, named `M_gap`. `analyze_422` is another feature-vector path. Not the stabilizer-entropy function.
- `engines/omniversal.rs` `Tuner::tune`: prompt-text entropy in, entropy of `context | proposition` out, difference called magic gap. Not mounted.
- `ascent/kolmogorov.rs` `MinimalDescription::encode`: a format string such as `beta1=0;STOQ` or `IRRED`, `is_optimal: true` on every branch, `complexity_class` always `"O(V+E)"`. `estimated_energy_per_site` is `-1` or `-1/(1+beta_1)`. No program is run, no shorter proof is searched, and the comparison class of proofs is not stated. `UrosStatus::from_minimal` sets `recognized: true` because the value came from Meta-18.
- `ascent/proof_types.rs`: the file calls Meta-18 a minimal stub. `lift_with_context` (line 82) builds a `ProofTerm` whose `elimination_trace` is empty or whose `cocycle_edges` is `0..betti_1`, then sets `verified: true`. That is a stamp, not a check. `TowerProofContext` in this file has one field, `elimination_steps` (line 56). `ascent/tower.rs` lines 132-138 construct `betti_1`, `elimination_steps`, and `rewrite_count`. Those fields do not match. This review did not compile, so this is a source mismatch only.
- `ascent/rewrite_engine.rs` `apply_rewrite`: keeps the rule iff `preserves_classification` is already true. `standard_rewrites` is three description strings. `compute_autopoietic_perturbation` pushes more description strings. No Hamiltonian is rewritten.
- `ascent/conformal.rs` `ConformalStructure::from_hom_space`: `partition_function` is `sign_sectors as f64`, `sign_positive: true` always, `conformal_anomaly: 0`, surviving angles are copies of `pi`. The test name `test_partition_function_always_positive` matches that assignment.
- `ascent/symmetry_break.rs` `compute_observables`: magnetization `1/sqrt(sectors)`, gap `1/sectors` or the constant `1.0`, correlation length `(betti_1+1)*2`. No Hamiltonian is diagonalized. `Phase::Broken { sector: 0 }` is chosen in both classified and sector-stoquastic branches.
- `ascent/topos_boundary.rs` `SignSheaf::from_chain_complex`: every local section is `HeytingTruth::top()`, and overlaps are the single bit `betti_1 == 0`. `GeometricMorphism::inverse_image` returns its input. `direct_image` maps Diamond to Goo.
- `ascent/affine.rs` `burn_frustrated_lattice_derivations`: inserts the strings `"FNA"`, `"CPMC"`, `"classical_sign_ansatz"` into a burn set. Nothing is run or shown to fail.


- `engines/yang_mills.rs` `analyze_yang_mills` (line 284): perturbative descent is `bv.cme_satisfied`; instantons are "non-abelian and `pi3_order() == 0`"; Gribov is "non-abelian and compact"; `mass_gap_expected` is that obstruction flag. No connection is integrated and no mass is computed.
- `engines/instanton.rs` `compute_descent_failure` (line 257): `perturbative_ok: true` by a comment citing Costello-Gwilliam. `implies_mass_gap` comes from `ThetaVacuum`. Sector count is `k_max`, not a computed instanton number.
- `engines/homotopy_hypothesis.rs` `bounty_047_computation_lambda`: fixes `h1_norm = 1.0` and `h2_norm = 0.5`, then sets `lambda_verified: true` and `complete_invariant_established: true`. The flags are written, not proved.
- `engines/crystallizer.rs` `crystallize`: rejects text whose `geometry.entropy > 0.8`, then attaches a lambda name from `MorphismType`. `fold_onto_calabi_yau` returns its argument. `calculate_hodge_numbers` counts the substrings `def `, `class `, `if `, `for `, `while `. `verify_vanishing_chern_class` checks string grounding, `dimensions() == 6`, and a side-effect flag. No Chern class is computed. No tests.
- `engines/k15_fusion.rs` `fuse`: if an agent named `"Sentinel"` is present, copy its string; else concatenate Monkey and Jester strings. No tests.
- `engines/k1_invariant.rs` `extract_invariants`: regex over text. No tests.
- `engines/omega_engine.rs` `OmegaEngine::judge`: lowercase substring match for `sovereign`, `rust`, `hallucination`, `approximate`, `void`, `reset`. The file header calls this a stub. Not mounted.
- `engines/dsl_architect.rs` `evaluates_substrate_viability`: `complexity_score >= 0.999`. `design_substrate_workflow` returns a fixed paragraph. Not mounted. Header says aspirational.
- `engines/lean4_bridge.rs` `lean4_check_invariant`: filesystem substring search, described in a comment as simulated. Not a Lean process.
- `engines/kan.rs`: `BindContinuation::apply` panics with `"Codensity Bind Stub Execution"`. Later `universal_kan_synthesis_compute` fills a weighted table. Autopoiesis uses the weight `exp(-1/priority)` capped at `0.9`. That weight is a score, not a Kan extension.
- `engines/sbe.rs` `compute_crf_tensor`: if a flag is set and `semantic_gap > 1e-5`, returns `1 + abs(ln(gap))` and phase `pi`.
- `engines/prompt_geometry.rs`, `engines/optic.rs` (`JsonOptic` path get/set; `optic.rs` is not mounted), `engines/spectral.rs` (context map named a spectral presheaf; not mounted): data holders and string or JSON walks. No invariant beyond the types.

`ascent/tower.rs` `omniversal_ascent` (line 62) calls the level functions in order, copies `betti_1` from Meta-12 into a `LatticeComplex` that stores the integer rather than recomputing homology, optionally replaces `sign_sectors` with `orbit_count`, and returns the Meta-20 classification. The pipeline runs. The objects it threads are the sketches above plus the Euler number. Tests from line 380 build chain, ring, square, kagome, honeycomb, and SYK adjacency lists and assert `SignFree` or `Classified`. Those assertions check this pipeline's own labels.

## What may still be useful

Use the graph functions and ignore the tower names.

The finite obstruction that later number-theory or sign work can point at is the cycle rank and the Z2 flux, not the word Dirichlet and not the ascent magic gap:

- `LatticeComplex::compute_betti_one`, `FermionHamiltonian::betti_1`, `betti_1_from_graph`, `h1_gf2`, `z2_index_of_cycle`, `h1_z2_class`, `Z2WorldlineGraph::frustration_analysis`.
- `sign_problem_solve` as a decision list over those bits plus the sign of two-body couplings and a caller-supplied `LatticeHint`. Keep the list as an operational specification. Do not treat `confidence: 1.0` or the paper names in the strings as witnessing.
- `Reactor::run` when `n_modes` is small enough that the explicit matrix is the object under test. The useful residue is `ReactorResult.trajectory`, which stores failed steps as well as the best step.
- `DirichletPrior::expected_probs` and `variance` as moments of a finite categorical prior over transform labels. `update_hebbian` only if the terms say "add a clamped score," not "conjugate update." There is no Dirichlet series in this file.
- `wick_check` and `compute_magic_gap_422` as numeric gaps on supplied amplitudes. State the input list as the comparison class. Do not identify either number with `Meta14::lift`.
- `find_critical_points` / `trace_thimbles` as a Newton-and-flow tool, with the file's own limit: saddle count is not `2^{beta_1}`.
- `verify_encode_decode_roundtrip` as a check of this path tree. One copy is enough (`hott_kernel.rs`). Drop `hott_kernel_v3.rs` unless a caller needs the `i32` API.
- `compute_orbit_reduction` for `beta_1 <= 20`, where the code enumerates. Leave the large-group generator average.
- `habit_crystallizer::Crystallizer::observe` only if failed outputs are stored. Today `Diverged` drops them. `export_hardened` is a ledger of repeated successes, which is a weaker residue.
- `batch_verify_cptp_monotonicity` only after the file is mounted. As written it is unused source.
- `FermionicPartitionEngine::compute` as a signed sum of a list the caller already has.
- `CategoricalBus` if some later code needs typed fan-out. It does not connect these engines now.
- `causal_set` dimension and action functions as combinatorial summaries of a poset, with the manifold test read as a threshold on those summaries.

`count_stoquastic_sectors` returning 0 for every positive Betti number means the tower and the latch do not implement the same rule. If one of them is kept, the other must not be described as the same check.

## Leave behind

- The Meta-11 through Meta-20 character names, the comments that say the ascent dissolves an NP-hard problem into counting, and any receipt that is a Boolean set to true: `ProvenClassification.verified`, `bounty_047` `lambda_verified`, `verify_boundary_squared_zero`, `lean4_check_invariant` when it only searches text.
- `kolmogorov.rs` as a lower bound. It has no task beyond labeling a classification, no comparison class of proofs, and a cost that is the length of its own format string.
- `crystallizer.rs` Calabi-Yau compaction. Failed prompts are an error return, not a recorded residue. Hodge numbers are keyword counts.
- Autopoietic module synthesis. The useful scrap is the gap list inside `SynthesisPlan`. The emitted `todo!` files and the Lean substring gate are not an implementation.
- `omega_engine.rs` keyword judge, `dsl_architect.rs` paragraph generator, `k15_fusion.rs` string pick, `k1_invariant.rs` regex, `omniversal.rs` prompt entropy, `spectral.rs`.
- `pdac_network_breach.rs` as oncology. `compute_mfas` can be read as a greedy arc deletion on a fixed digraph. The node names do not make that a check of a tumor.
- Duplicate magic-gap stories: feature-vector `symmetry_breaking.rs`, prompt `omniversal.rs`, sheaf-flag `magic_gap_gate.rs`, Wick residual, and stabilizer entropy. Only the last two take amplitudes.
- `acset.rs` `limit` and `migrate`. The bounds check in `set_subpart` is real and small, and the module is unwired. The comment in `set_subpart` also says padding with `0` treats a missing key as a valid id.
- `ChainComplex::homology` until `d^2` is actually multiplied. Use `betti_1_from_graph` for graphs.
- `burnside_estimate` strategy 2.
- `hott_kernel_v3.rs` as a second kernel.
- Yang-Mills and instanton mass-gap flags. They branch on abelian versus not.
- `compute_crf_tensor`.

## Source index

Verdicts: **keep** means the named function is a finite check that matches what it returns. **adapt** means there is real arithmetic or a real branch, and the claimed invariant is wider than the check, or the file is unwired, or a second function in the same file is a stamp. **leave** means metaphor, stamp, keyword, empty body, or panic. Tests listed were seen, not run.

| File | Class | Verdict | Function that justifies it |
| --- | --- | --- | --- |
| `engines/coend_sign.rs` | algorithm | keep | `h1_gf2` |
| `engines/sign_problem.rs` | algorithm | keep | `LatticeComplex::compute_betti_one` |
| `engines/reactor.rs` | algorithm | keep for the graph; adapt for the loop | `betti_1`, `h1_z2_class`; `Reactor::run` records the trace |
| `ascent/cohomological.rs` | mixed | keep the Euler count; leave the `d^2` method | `betti_1_from_graph`; `verify_boundary_squared_zero` returns `true` |
| `engines/cech_cohomology.rs` | algorithm on a graph | adapt | `z2_index_of_cycle`; file says it is not the Python sheaf |
| `engines/magic_gap.rs` | algorithm | adapt | `compute_magic_gap_422`, `Z2WorldlineGraph::frustration_analysis` |
| `engines/sign_problem_latch.rs` | operational specification | adapt | `sign_problem_solve` |
| `engines/fermion_engine.rs` | algorithm | adapt | `wick_check` |
| `engines/lefschetz_thimble.rs` | algorithm | adapt | `find_critical_points`, `trace_thimbles` |
| `engines/majorana_transform.rs` | algorithm | adapt | `jordan_wigner_transform`, `bravyi_kitaev_transform` |
| `engines/categorical_z.rs` | algorithm, no test module | adapt | `IndexInvariants::compute`; `run_categorical_z_analysis` only prints |
| `engines/cptp_proof_engine.rs` | algorithm, not mounted | adapt | `batch_verify_cptp_monotonicity` |
| `engines/sbe.rs` | algorithm on bigrams | adapt | `text_to_density_matrix`, `DensityMatrix::purity` |
| `engines/spectral_sequence.rs` | algorithm | adapt | `build_d0_and_run` |
| `engines/zx_calculus.rs` | algorithm on a diagram | adapt | `diagnose_sign_problem` |
| `engines/born_rule_engine.rs` | algorithm | adapt | `BornRuleEngine` via nerve Betti and decoherence diagonal |
| `engines/decoherence_functional.rs` | algorithm | adapt | history bilinear form used by the Born engine |
| `engines/quantum_presheaf.rs` | algorithm | adapt | restriction by partial trace on causal past dimension |
| `engines/efe.rs` | algorithm | adapt | `kl_divergence` |
| `engines/dirichlet.rs` | algorithm, wrong name for number theory | adapt | `expected_probs`, `variance`; not an L-function |
| `engines/habit_crystallizer.rs` | algorithm | adapt | `observe`, `export_hardened`; failures are not stored |
| `engines/hamiltonian_functor.rs` | algorithm | adapt | `lift` |
| `engines/hott_kernel.rs` | algorithm on a path tree | adapt | `verify_encode_decode_roundtrip` |
| `engines/causal_set.rs` | algorithm | adapt | `myrheim_meyer_dimension`, `manifold_likeness_test` |
| `engines/conformal_volume.rs` | algorithm | adapt | `conformal_volume_verdict` |
| `engines/conformal_ward.rs` | algorithm | adapt | two-point block and `WardVerifier` tests |
| `engines/operator_algebra.rs` | algorithm | adapt | `commutator` |
| `engines/spin_systems.rs` | algorithm | adapt | `pauli_x` and the other explicit matrices |
| `engines/probabilistic_theory.rs` | algorithm | adapt | `interference_metric_born` |
| `engines/py_partition.rs` | algorithm | adapt | `FermionicPartitionEngine::compute` |
| `engines/thermodynamic_gate.rs` | algorithm | adapt | `evaluate`; `kolmogorov_proxy` is a compression ratio |
| `engines/topos_quantum.rs` | algorithm on finite contexts | adapt | `inner_daseinise` |
| `ascent/orbit_reduction.rs` | mixed | adapt | `compute_orbit_reduction` for `beta_1 <= 20`; leave `burnside_estimate` past order 5000 |
| `ascent/hott.rs` | mixed | adapt | `ClassifyingSpaceZ2::count_maps`; `count_stoquastic_sectors` is the constant 0 when `beta_1 > 0` |
| `ascent/tower.rs` | pipeline | adapt | `omniversal_ascent`; field mismatch with `TowerProofContext` |
| `ascent/mod.rs` | types | adapt | `FspProblem`, `FspClassification` |
| `engines/autopoietic_synthesis.rs` | mixed | adapt the gap list; leave the stubs | `run_synthesis_cycle`; generated body is `todo!` |
| `engines/pdac_network_breach.rs` | algorithm under a medical name | adapt the heuristic; leave the claim | `compute_mfas` |
| `engines/kan.rs` | mixed | leave the bind; the weight table is a score | `BindContinuation::apply` panics |
| `engines/acset.rs` | stub plus a bounds check | leave | `limit` returns an empty `Acset` |
| `engines/crystallizer.rs` | physics-named sketch | leave | `fold_onto_calabi_yau`, `calculate_hodge_numbers` |
| `engines/homotopy_hypothesis.rs` | sketch | leave | `bounty_047_computation_lambda` |
| `engines/yang_mills.rs` | sketch | leave | `analyze_yang_mills` |
| `engines/instanton.rs` | sketch | leave | `compute_descent_failure` |
| `engines/symmetry_breaking.rs` | sketch | leave | `analyze` (feature-vector gap) |
| `engines/k15_fusion.rs` | sketch | leave | `fuse` |
| `engines/k1_invariant.rs` | sketch | leave | `extract_invariants` |
| `engines/omega_engine.rs` | stub | leave | `OmegaEngine::judge` |
| `engines/dsl_architect.rs` | stub | leave | `design_substrate_workflow` |
| `engines/omniversal.rs` | sketch, not mounted | leave | `Tuner::tune` |
| `engines/hott_kernel_v3.rs` | duplicate, not mounted | leave | same `encode` as `hott_kernel.rs` |
| `engines/lean4_bridge.rs` | string search | leave | `lean4_check_invariant` |
| `engines/spectral.rs` | sketch, not mounted | leave | context map |
| `engines/thermodynamics.rs` | compression ratio, not mounted | leave | `calculate_kolmogorov_proxy` (duplicate of the gate proxy) |
| `engines/optic.rs` | JSON walk, not mounted | leave | `JsonOptic` |
| `engines/prompt_geometry.rs` | classifier on text | leave | no finite invariant beyond the regex class |
| `ascent/magic_gap_gate.rs` | sketch | leave | `Meta14::lift` |
| `ascent/kolmogorov.rs` | sketch | leave | `MinimalDescription::encode` |
| `ascent/proof_types.rs` | stub | leave | `Meta18::lift_with_context` sets `verified: true` |
| `ascent/rewrite_engine.rs` | sketch | leave | `apply_rewrite` checks a caller-supplied bool |
| `ascent/conformal.rs` | sketch | leave | `ConformalStructure::from_hom_space` |
| `ascent/symmetry_break.rs` | sketch | leave | `PhysicalGroundState::compute_observables` |
| `ascent/topos_boundary.rs` | sketch | leave | `SignSheaf::from_chain_complex` |
| `ascent/affine.rs` | sketch | leave | `burn_frustrated_lattice_derivations` |
| `quantum.rs` | algorithm, unwired to engines | adapt if a caller has vectors | `von_neumann_entropy` |
| `bus.rs` | algorithm | adapt | `CategoricalBus::publish` |
| `config.rs` | schema | leave as engine wiring | `OmegaConfig::load`; does not build engines |

No engine file is empty. The stubs are `omega_engine.rs` (keyword match, self-labeled), `acset.rs` `limit` and `migrate` (empty result), `kan.rs` codensity bind (panic), `dsl_architect.rs` (formatted paragraph), and `proof_types.rs` (stamp). Autopoietic synthesis is the only writer of `todo!`, and it writes that into a string, not into its own control flow.
