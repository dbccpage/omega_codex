# Results for the 44 shortlisted targets

Of the 44 candidates screened from the next 500 ready rows, 41 now have a discharge in the DAG. Three original statements remain open: [clock synchronization](#owe-3287--rate-mismatch-under-additive-clock-synchronization), [orbit selectors](#owe-3566--orbit-selectors-and-the-fixed-point-condition) and [trace stability](#owe-3581--protection-and-the-scope-of-trace-stability). Two pairs of queue IDs each request the same result (3277/3278 and 3329/3580), giving 42 distinct result owners. The original queue positions and citations are in the [shortlist](../ready_intake_100/next_500_candidates.tsv).

Six native Lean receipts cover 83 declarations. Each receipt lists the exact dependencies of each theorem and the source digests of its transitive imports. The only dependencies in the axiom census are `propext` and `Quot.sound`. Lean independently evaluates the 256 trapezoid enclosures with denominators cleared. The rational Rust implementation checks the same grid, and the clock tests check repair, calibration and elapsed duration.

## Source and replay

The base checkout is `f1dde08f8b2467d17a7896e75a189717b25e1015`. The receipt modules reuse in-tree proofs and reconstruct the required LGGR counts, finite sums and obstructions. The diagonalization source requires two additional files from the same [upstream experiment](https://github.com/dbccpage/19L57G1/tree/45bb09864f9b52ed5ecf66e977ca81f0ed623de7/research/higher_order_diagonalization/lean). The [observer](../../../../lean4/DerivationSources/integration/shortlist_44/observer/ObserverHierarchy.lean) and [capacity](../../../../lean4/DerivationSources/integration/shortlist_44/observer/SeparationCapacity.lean) files are verbatim copies. The checked diagonalization theorem uses capacity 2^k at resolution k.

The forest receipt includes the five finite LGGR VIII claims and their definitions. The kernel receipt derives the detector counts from native evaluation triples and distributes integer weights over each listed boundary row. The cited detector and proposal theorems also compiled separately on their historical types. The eight quotient theorem types match the cited Anomalon source, including their universe parameters. All six modules import together. A separate environment census checked every declaration in all 53 newly listed Lake roots against the repository’s axiom ceiling.

Run from the repository root with the pinned Lean toolchain and Rust workspace. The Lean commands build each module, recount its declarations and compare to the reviewed receipt.

```sh
for module in ExactFixtures ForestObstructions WeightedKernels FiniteCheckers QuotientFactors PresentationObligations; do
  cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module "Reasoning.$module" --verify-receipt || exit 1
done
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --test test_lean_receipts
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_check_ftc_python_slices
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test m1_starting_point_audit group_a_obstructed_triangle
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test m1_starting_point_audit group_b_
```

## Queue results

### OWE-3257 · An acyclic path with a failing peel order

**DER-16380 · discharged**. The supplied order [(1,2),(0,1),(2,3)] gives an acyclic undirected graph. Neither endpoint of its first edge is fresh in the remaining edges, so the supplied-order Peel predicate fails. [source](../../../../lean4/Handoffs/LggrForest/ForestAcyclicity.lean) · [receipt](evidence/ForestObstructions.json)

### OWE-3258 · Component roots characterize connectivity

**DER-16381 · discharged**. On any finite list of undirected edges on natural-number vertices, the computed roots of a and b agree exactly when a and b are connected. This includes isolated vertices. [source](../../../../lean4/Handoffs/LggrForest/ForestAcyclicity.lean) · [receipt](evidence/ForestObstructions.json)

### OWE-3262 · Certified polynomial trapezoid enclosures

**DER-16382 · discharged**. On [0,1], each monomial of the second derivative has absolute value bounded by j(j−1)|c_j|. Summing gives M2 and the composite trapezoid error bound M2/(12N²). Exact rational arithmetic encloses 1/3, 1/4, 1/5 and −1/12 for x², x³, x⁴ and x³−x² respectively at every N from 1 to 64. [source](../../../../code/rust/src/checks/checks_g03/src/ftc_defect.rs) · [receipt](evidence/ExactFixtures.json)

### OWE-3271 · Three compatible modular solutions

**DER-16383 · discharged**. The residues 1, 1, 5 solve 3x+1=0 modulo 2, 4 and 8 and project successively. No integer solves 3x+1=0. The stated finite product and global reading differ by −1. [source](../../../../lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean) · [receipt](evidence/ForestObstructions.json)

### OWE-3272 · Integral cycle residual has unit lower bound

**DER-16384 · discharged**. Every vertex coboundary has zero forward sum on the three-edge cycle. A nonzero integral circulation forces the sum of absolute edge residuals against every vertex potential to be at least one. [source](../../../../lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean) · [receipt](evidence/ForestObstructions.json)

### OWE-3273 · A closed nonexact five-edge reading

**DER-16385 · discharged**. Coboundaries vanish on the filled triangle. On the five edges 01,12,02,23,03 the reading (0,0,0,1,0) also vanishes there. Its final three edge constraints require incompatible vertex values, so it has no global potential. [source](../../../../lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean) · [receipt](evidence/ForestObstructions.json)

### OWE-3274 · Four compatible dyadic stages

**DER-16386 · discharged**. The supplied residues solve 3x+1=0 at moduli 2, 4, 8 and 16 with each consecutive projection compatible. Divisibility by 3 rules out an integer root. The receipt covers four finite stages. [source](../../../../lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean) · [receipt](evidence/ForestObstructions.json)

### OWE-3275 · Gram nullspace and signed probes

**DER-16387 · discharged**. For Q(x₁,x₂)=x₁ and H(x₁,x₂)=(x₁,0), the two kernels coincide. Every axis vector (0,t) is invisible even after applying an arbitrary readout to Q. The two sign-cube sums recover 4g₁ and 4g₂. [source](../../../../lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean) · [receipt](evidence/ForestObstructions.json)

### OWE-3276 · Defect counts on locally green samples

**DER-16388 · discharged**. If every evaluation triple in the finite sample is locally green, LRGR and PGD have count zero. NGD equals EGD, which is the sample length minus the number of global passes. [source](../../../../lean4/DerivationSources/09_information/lggr_detector_recovery/DetectorRecovery.lean) · [receipt](evidence/WeightedKernels.json)

### OWE-3277 · Proposal-weighted kernel factorization

**DER-16389 · discharged**. On each listed segment pair, factor the global integer evaluator, proposal and action into right and left factors. Distributing the finite sum equates the flat weighted kernel with the matrix kernel of the two weighted evaluators. [source](../../../../lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean) · [receipt](evidence/WeightedKernels.json)

### OWE-3278 · Proposal-weighted kernel factorization

**DER-16389 · discharged**. On each listed segment pair, factor the global integer evaluator, proposal and action into right and left factors. Distributing the finite sum equates the flat weighted kernel with the matrix kernel of the two weighted evaluators. [source](../../../../lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean) · [receipt](evidence/WeightedKernels.json)

### OWE-3279 · Weighted sums on a decomposed corpus

**DER-16390 · discharged**. For the supplied G1 decomposition, the Boolean evaluator on a concatenation is conjunction, and the action and proposal multiply. The evaluated sum of proposal times action equals the sum over boundary classes of right and left weighted sums multiplied together. [source](../../../../lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean) · [receipt](evidence/WeightedKernels.json)

### OWE-3286 · Triangle clock repair floor

**DER-16391 · discharged**. Offsets 1/2, 1/3 and 1/4 sum to 13/12. Vertex corrections telescope around the three edges, so the unweighted L1 residual costs at least 13/12. Matching two edges concentrates the residual on the third and attains the bound. The rational certificate returns phi1=gamma2=13/12. [source](../../../../code/rust/tests/m1_starting_point_audit.rs) · [receipt](evidence/ExactFixtures.json)

### OWE-3287 · Rate mismatch under additive clock synchronization

**DER-16392 · original obligation open**. For A(k)=k and B(k)=2k+1/2, the offsets at ticks 0 and 1 are −1/2 and −3/2. Their difference is 1. No additive offsets synchronize both. Any shared nonzero change of units preserves the mismatch. If clock-specific affine scales are admitted, (B−1/2)/2=A at every tick. The comparison class decides the claim. [source](../../../../code/rust/tests/m1_starting_point_audit.rs) · [receipt](evidence/FiniteCheckers.json)

### OWE-3288 · Elapsed proper time depends on the worldline

**DER-16393 · discharged**. In the exact rational timelike fixture, the direct path from (0,0) to (10,0) has duration 10. The path through (5,3) has duration 4+4=8. An endpoint potential has the same increment on both paths and cannot realize these durations. [source](../../../../code/rust/tests/m1_starting_point_audit.rs) · [receipt](evidence/ExactFixtures.json)

### OWE-3306 · Accepted expressions have typing derivations

**DER-16394 · discharged**. When the fuel-bounded checker returns the packaged type and derivation, that derivation certifies the input expression in the supplied context. The result is conditional on acceptance. [source](../../../../lean4/autop/AutoPFinite/Core.lean) · [receipt](evidence/FiniteCheckers.json)

### OWE-3307 · Successful execution yields a typed value

**DER-16395 · discharged**. For a closed expression whose execution returns a type and data, the expression has a derivation of that type and its erased result satisfies ValueTyped. The execution result supplies both witnesses. [source](../../../../lean4/autop/AutoPFinite/Core.lean) · [receipt](evidence/FiniteCheckers.json)

### OWE-3311 · Chord-square circuit reads the face defects

**DER-16396 · discharged**. For every five-edge word and vertex label word, the circuit’s two face outputs equal the editable chord-square face defect. [source](../../../../lean4/atpu/AtpuC5Circuit.lean) · [receipt](evidence/FiniteCheckers.json)

### OWE-3312 · Flat circuit outputs characterize assembly

**DER-16397 · discharged**. Both circuit face bits vanish exactly when the five-edge word assembles in the editable chord-square model. The equivalence holds for every input label word. [source](../../../../lean4/atpu/AtpuC5Circuit.lean) · [receipt](evidence/FiniteCheckers.json)

### OWE-3313 · Flat circuit outputs admit vertex labels

**DER-16398 · discharged**. Both face bits vanish exactly when there exists a vertex labeling whose binary coboundary reproduces the input on each of the five edges. [source](../../../../lean4/atpu/AtpuC5Circuit.lean) · [receipt](evidence/FiniteCheckers.json)

### OWE-3314 · Finite observers identify two distinct regimes

**DER-16399 · discharged**. A depth-k observer assigns every signature a natural number strictly below 2^k, giving at most 2^k distinct outputs. The 2^(k+1) test regimes are pairwise nonisomorphic. Applying finite pigeonhole to the first 2^k+1 indices yields equal evaluations on a nonisomorphic pair. [source](../../../../lean4/DerivationSources/integration/recovered_sources/19L57G1/Diagonalization.lean) · [receipt](evidence/FiniteCheckers.json)

### OWE-3318 · Delta descent modulo a setoid

**DER-16400 · discharged**. Delta descends on the two residual-quotient arguments with output modulo S exactly when delta is congruent modulo S. Two pairs of equivalent representatives whose deltas are unrelated by S refute any such factor. [source](../../../../lean4/DerivationSources/integration/recovered_sources/anomalon/PrimitiveDifference.lean) · [receipt](evidence/QuotientFactors.json)

### OWE-3319 · Invariant and paired descent modulo setoids

**DER-16401 · discharged**. A quotient-valued invariant factors exactly when it is congruent modulo S. Pairing two invariants gives a factor modulo the product setoid exactly when both components factor. A single zero-related pair violating the second setoid relation obstructs the joint factor even when the first descends. [source](../../../../lean4/DerivationSources/integration/recovered_sources/anomalon/PrimitiveDifference.lean) · [receipt](evidence/QuotientFactors.json)

### OWE-3320 · Pair descent is componentwise

**DER-16402 · discharged**. A pair of invariants factors through the residual quotient exactly when both components do. Projecting a factor gives the two component factors, and pairing those factors constructs the converse. [source](../../../../lean4/DerivationSources/integration/recovered_sources/anomalon/PrimitiveDifference.lean) · [receipt](evidence/QuotientFactors.json)

### OWE-3321 · Context fingerprint separates local from joint descent

**DER-16403 · discharged**. For the context fingerprint, equal local readings and distinct global readings at x and y witness a joint failure in arbitrary contexts c₀ and c₁. The local reading factors through the residual quotient. [source](../../../../lean4/DerivationSources/integration/recovered_sources/anomalon/PrimitiveDifference.lean) · [receipt](evidence/QuotientFactors.json)

### OWE-3323 · Extensional regimes accept the same responses

**DER-16404 · discharged**. RegimeExt preserves and reflects validResponse at the same indices and item list. Replacing a regime by an extensionally related regime therefore preserves the admissible responses. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/Ext.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3326 · Common refinement closes a witnessed break

**DER-16405 · discharged**. On finite D, let b witness an internal symmetry break between p and q. Every common refinement r splits b’s witness pair, loses that symmetry, has more represented classes than p, and leaves neither a directional residual nor the specified symmetry break from r to q. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/ResidualClosure.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3327 · Common refinement strictly increases class count

**DER-16406 · discharged**. For the supplied internal symmetry break on D, every r through which both readings factor separates a pair merged by p, giving classCount(D,[p]) < classCount(D,[r]). [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/ResidualClosure.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3328 · Dropping rule items preserves validity

**DER-16407 · discharged**. For a valid finite response, filtering out all rule items produces another valid response at the same regime and pair. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/RuleBridge.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3329 · A rule item excludes minimum length

**DER-16408 · discharged**. If a valid response contains newRuleAll f, dropping the rule items preserves validity and arity sum while strictly decreasing list length. The original cannot minimize length among valid responses. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/RuleBridge.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3330 · Renaming preserves and reflects response validity

**DER-16409 · discharged**. For a domain renaming of size n, assume in-range instance arguments, ordered in-range requirements and in-range queried indices. The padded item renaming is valid at the renamed pair exactly when the original response is valid. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/TransitionTransport.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3566 · Orbit selectors and the fixed-point condition

**DER-16410 · original obligation open**. For an inhabited Break, equivariance and orbit constancy force a fixed point of its fixed-point-free reflection. In the general action model a selector exists exactly when there is a common fixed point on the inhabited carrier. No fixed-point-free involution exists on Tri. The identity action on Unit admits the identity selector, which is orbit-constant and equivariant. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/Breaking.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3567 · Repair or tied extension on a common state

**DER-16411 · discharged**. Project a common state to a repair world using precisely its retained and protected requirements, and preserving its views, carrier, budget and license. On a well-formed projection, an obstructed pair has a repair or an exhaustion certificate with [i] and [j] in the extension family. Separate concrete states exhibit positive witness without separation and separation without positive witness. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/Completion.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3570 · Controller simulations preclude initiality

**DER-16412 · discharged**. The enumerated class has 1024 controller kinds, of which 128 are response-live. Every controller pair admits distinct simulations, excluding an initial controller. A separate pair of distinct strict simulations witnesses failure of global genesis-preserving uniqueness. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/ControllerCategory.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3571 · Fidelity paths, holonomy and label descent

**DER-16413 · discharged**. In the translation network, two classes agree exactly when a coherent fidelity path exists. A moving holonomy residual precludes faithful network descent. A label descends exactly when it is invariant under fidelity. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/FidelityClosure.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3572 · Internal response families preserve the carrier

**DER-16414 · discharged**. Every internal replay fixes the graph stores, and no nextFamilyP block grows the carrier. In a live, well-formed state with an existing parent, the supplied upBlock increments the occurrence and each of the three graph relation store lengths by one. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/GraphGenesis.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3575 · Coherence characterizes common descent

**DER-16415 · discharged**. For a totalization of the scoped translations, a faithful common descent exists exactly when round trips cohere. A translation gap precludes any totalization. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/PresentationDescent.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3576 · Failed factorization forces a strict class split

**DER-16416 · discharged**. On the finite domain, presentation identity is equivalent to fiber identity and to residual emptiness. If q does not factor through p, a pair merged by p and distinguished by q splits in every common refinement and strictly increases the represented class count over p. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/PresentationRelativity.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3577 · Two finite presentation categories lack terminals

**DER-16417 · discharged**. In the three-point presentation category no object receives even one morphism from every object. In the two-point-source category no object receives a unique morphism from every object. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/PrimitiveCats.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3578 · Represented progress with a live premise

**DER-16418 · discharged**. A well-formed violated pair admits a repair or an accepted singleton augmentation that satisfies it. The pair (0,1) in schedWorld2 satisfies both premises. Zero budget blocks marking, absent license blocks adding a view, and a step other than a new requirement preserves quiescence. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/Represented.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3579 · Closed runs obey the pair-count bound

**DER-16419 · discharged**. From well-formed ordered duplicate-free initial requirements, closed runs keep the carrier unchanged and grow the requirement list by the number of rounds, preserving distinctness and order within each pair. Thus twice the sum of initial requirements and rounds is at most n(n−1). [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/Rounds.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3580 · A rule item excludes minimum length

**DER-16408 · discharged**. If a valid response contains newRuleAll f, dropping the rule items preserves validity and arity sum while strictly decreasing list length. The original cannot minimize length among valid responses. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/RuleBridge.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3581 · Protection and the scope of trace stability

**DER-16420 · original obligation open**. Protected separation persists on every trace. A halted state separates stably without protection on all traces, while the live unfunded example gives stability only for restricted traces. On a declared observation, quiescence is equivalent to separation of all protected witnessed pairs. Funding the live example and protecting (1,2) gives an explicit six-event trace that destroys separation of (0,1). [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/StableContent.lean) · [receipt](evidence/PresentationObligations.json)

### OWE-3583 · Unique effect class for an accepted step

**DER-16421 · discharged**. Under WFClass and acceptance, each event signature belongs to a unique effect class. Acceptance agrees with the guard. Injectivity separates the 13 declared signatures, and erasing guards leaves a codebook of size 12. [source](../../../../lean4/DerivationSources/integration/recovered_sources/external_sources/19L57G1/lean4/Derivation/TransitionAlphabet.lean) · [receipt](evidence/PresentationObligations.json)
