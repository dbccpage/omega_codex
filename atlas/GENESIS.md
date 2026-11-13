# Genesis: the Omega Codex told from the first mark upward

*A story of the cosmos in which every step carries its receipt, and every debt is written where it was incurred.*

This page opens the Atlas story of the Omega Codex. It tells, in prose and mathematics, how far the Codex climbs from a single mark toward a language of its own, and what it has borrowed on the way. The ten chapters under [`atlas/codex/`](codex/) follow the seven rungs of the Codex spine ([`docs/codex_spine.md`](../docs/codex_spine.md)) and then the bands of work that sit beside the ladder. The [cosmos map](https://claude.ai/artifact/7d5sPbFByjknzmkdcT5z4f) draws the same ground as a picture: one tile per node, rung by rung.

## How to read the receipts

Every sentence that asserts a result names the node of the derivation graph ([`dag/derivation_dag.json`](../dag/derivation_dag.json)) that holds it, in square brackets: [DER-333] for a derived node, [OWE-02] for an owed one, [IMG-10] for an imagined one. At the foot of each chapter a receipts table, generated from the graph by [`tools/atlas_receipts`](../tools/atlas_receipts/src/main.rs), gives each cited node's bucket, its place on the spine, its Lean file, its verification receipt and its derivation paper. Running `cargo run --offline --manifest-path tools/atlas_receipts/Cargo.toml -- --root . --check` fails if any page cites a node the graph does not have, if a table has drifted from the graph, or if a page of the declared inventory (this page and the chapters listed under Contents) is missing.

The tables are evidence pointers, not entailment checks. They say where a node's statement, proof and receipt are kept; they do not show that a sentence follows from the node it cites. That was checked by review against the node statements and, where a sentence uses a definition, against the Lean file. Where the review found a node's statement and its own Lean file disagreeing, the chapter says so; the cases are listed below under "Gaps in the evidence".

The graph sorts its 490 nodes into three buckets.

- **DERIVED** nodes are statements checked in constructive Lean 4 (no `sorry`, no `Classical.choice`) or by finite checks, in a model the node declares. The finite checks are now Rust; some older nodes were first checked by Python scripts, and those historical runs are not counted as Rust runs. Some are **conditional**: checked, but with a premise that is an owed node, which the chapter then names.
- **OWED** nodes are debts. Some are admissions supplied on purpose and priced, such as the host logic itself [OWE-01]. The rest are open obligations: statements the Codex needs and does not yet have.
- **IMAGINED** nodes are planned stages. They are named so that the plan is visible; nothing in this Atlas treats them as results.

Three habits run through every chapter, and they are the point of the exercise.

1. A receipt is a checked statement in a supplied model. Most are formal distinctions or structural obstructions; a few nodes declare themselves operational specifications of a procedure, and the chapters say which. None is a performed witnessing of anything in the world. Where a chapter borrows a word from physics, it is because a node makes a comparison with a known theory, and the chapter says so.
2. A minimum or a lower bound is stated with its task, its comparison class and its cost measure, as the node states it.
3. Where the story needs a gloss that no node states, the text marks it as a reading.

## The story in brief

**1. The Floor.** The story begins with one occurrence whose two ends are not glued together. Pointed at its two ends, this one-occurrence object has exactly one map into every pointed witnessed relation in its class, and it is isomorphic to the oriented two-point object [DER-333, DER-102]. On a supplied pair the least relation is the single edge from the first point to the second [DER-331], and of 32 classes of maps one can allow, the chapter records which keep the two-point object initial [DER-335]. The bill for this beginning is short and is written down: a constructive host logic [OWE-01] and an inhabited off-diagonal mark [OWE-02]. The honest verdict is that the floor is met with two-ness borrowed: the difference between the two ends comes from the host's `false ≠ true`, and no node derives it. See [Chapter 1](codex/01_floor.md).

**2. Distinction.** From the pair come apartness, sameness and the bit. One primitive difference admits nine readings, related by an implication matrix in which four cells into the located reading remain open [DER-103, OWE-44]. Each strengthening of apartness has a price in the host's logic: cotransitivity costs weak excluded middle and stability costs double-negation elimination [DER-90]. On the two-slot carrier the Boolean operations are recovered, and with an admitted NAND every finite Boolean function has a formula [DER-183]; the exchange of the two points has exactly two characters, the trivial one and the sign [DER-330]. See [Chapter 2](codex/02_distinction.md).

**3. Succession.** Given a step rule, histories compose, cumulative measures never return [DER-18], retention is the greatest bisimulation [DER-35], reachability by additions is containment with a unique length [DER-149], and a cancellative count completes to a group [DER-60]. What the rung does not have is a step that is not supplied: every step rule is given from outside [OWE-07, OWE-13], and the natural numbers are used from the host rather than recovered. See [Chapter 3](codex/03_succession.md).

**4. Information.** Telling things apart has an exact price. An adaptive protocol that asks equality questions of pairs among $n$ points needs $n(n-1)/2$ questions in the worst case, and no fewer, before it has sharply acquired every possible answer pattern; this node is written as an operational specification of the protocol [DER-122]; $N$ marks have injective binary codes of fixed width $w$ exactly when $N \le 2^w$ [DER-184]; there are fewer small NAND circuits than truth tables, so some function goes uncomputed [DER-185]; and counting with disjoint additivity forces an $\ell_1$ cost on a declared window [DER-76]. These are counting bounds. The exit test asks for Shannon's source coding bound, and entropy needs a real-number host the Codex does not yet supply [OWE-59]. See [Chapter 4](codex/04_information.md).

**5. Presentation.** A thing can be given in more than one way. The rung builds the coarsest behavioural quotient [DER-39], congruence completion as an initial object [DER-40], normal forms through a constructive Newman lemma [DER-89], and transport of soundness along faithful representations [DER-41]. Completions and limits are admitted, not built [OWE-10]. See [Chapter 5](codex/05_presentation.md).

**6. Identity of presentations.** When may two presentations be treated as one? A natural section exists exactly when some admissible pair is fixed by the declared transports: on one object, by the endomorphism itself [DER-15]; on a declared family, by the generator condition on every arrow, or, when roots are constant along arrows, by every closed walk at the root [DER-132]. Triviality of the holonomy as a whole is not the criterion: a loop can move a pair and a section still exist [DER-132]. (The spine's summary line on this branch says "trivial holonomy"; read it as this fixed-pair form, which is also the wording the rung 6 pull request proposes for the spine.) Further, readings are invariant under isomorphism [DER-105]; and a finite groupoid is coordinatised by the automorphisms of a root [DER-256]. No node yet states that equivalent presentations may be identified, and the record-level laws such a statement needs are owed [OWE-30]. The rung is not met. See [Chapter 6](codex/06_identity.md).

**7. Own language.** At the top of the ladder the Codex should speak for itself. Word rewriting is in hand [DER-182], Turing machines are simulated by rewriting in both directions [DER-187], diagonal arguments give obstructions [DER-108, DER-188], and a class-relative self-description is proved unique in its class [DER-16]. But a fixed interpreter [OWE-55], an unbounded supply of fresh marks [OWE-56] and the cost model [OWE-54] are borrowed, every proof is checked by Lean as an outside host, and the self-hosting checker exists only as a plan [IMG-10]. The rung is not met. See [Chapter 7](codex/07_own_language.md).

**Off the ladder.** Three chapters cover the work the spine has not yet placed on a rung. [Chapter 8](codex/08_obstruction_geometry.md) is the geometry of obstruction: cochains, coboundaries, the repair quotient and its first cohomology [DER-51], and the three-window parity cycle that is satisfiable on every window and on every overlap yet has no global section [DER-52]. [Chapter 9](codex/09_toward_the_cosmos.md) gathers the comparisons with physics and quantum theory, finite models in declared carriers, together with the planned stages that would carry the story further [IMG-04]; under the direction of 2026-11-12 these are targets to recover later, not foundations. [Chapter 10](codex/10_the_ledger.md) holds the records about the work itself: audits, replays, authority boundaries and outside tools.

## Where the story stands

| Rung | Exit test | Status on the spine |
| --- | --- | --- |
| 1. Floor | The beginning is one object with a bill of what was supplied, and no smaller bill is known. | Met, with two-ness borrowed from the host |
| 2. Distinction | Boolean logic recovered from the difference, with the price of excluded middle stated. | Partly met |
| 3. Succession | Counting and the naturals recovered from succession, with the composition law priced. | Partly met |
| 4. Information | Shannon's source coding bound recovered in the Codex's terms. | Partly met |
| 5. Presentation | For two presentations of one thing, sameness decided or its price stated. | Partly met |
| 6. Identity of presentations | A univalence statement for finite presentations, or a recorded obstruction to one. | Not met |
| 7. Own language | The Omega engine builds from the Codex alone. | Not met |

The statuses are those of the first sort of the spine (2026-11-12), which placed every node by its title, layer and bucket without re-reviewing any theorem. They are copied here, not judged afresh. The rung pull requests now under review would change some of them, and they will be updated here, with the new nodes cited, only once those land.

## Gaps in the evidence

In each case below, a node's statement says more than, or something other than, what its own Lean file or the theorems recorded with it carry. The historical statements are left as they are in the graph. The chapters report what the Lean file carries and name the gap; none of these gaps is closed here.

| Node | What the statement says | What the recorded evidence carries | Chapter |
| --- | --- | --- | --- |
| [DER-132] (and the spine's rung 6 line) | Natural section iff trivial holonomy (spine shorthand) | A pair fixed by every closed walk (constant roots) or the generator condition; trivial holonomy is not the criterion | [6](codex/06_identity.md) |
| [DER-51], [TFQ-0003] | Each describes the other's filled-triangle fixture | Defect $(1,1,0)$ gives 2; defect $(1,0,0)$ gives 1 | [8](codex/08_obstruction_geometry.md) |
| [DER-48] | $\ell_1$ and $\ell_\infty$ operator-norm bounds | Size and recurrence bounds over the naturals | [8](codex/08_obstruction_geometry.md) |
| [DER-67] | Extensions $2k$ and $2k+1$ | Extensions $a$ and $a+N$ | [5](codex/05_presentation.md) |
| [DER-10] | 1024 tables $F(x, m, e)$ | 1024 packets, $16 \cdot 4 \cdot 16$; no correspondence with arbitrary $F$ is stated | [3](codex/03_succession.md) |
| [TFQ-0566] | Cost floor 2 for irreflexive cuts | Theorems with no cost in them | [10](codex/10_the_ledger.md) |
| [TFQ-0606] | Hölder bound on cumulative error | Two zero-norm lemmas | [9](codex/09_toward_the_cosmos.md) |
| [TFQ-0610] | Pythagorean rate law | A Duhamel observable bound | [9](codex/09_toward_the_cosmos.md) |
| [TFQ-0611] | Graph-state visibility gap | Presheaf and CHSH facts | [9](codex/09_toward_the_cosmos.md) |
| [TFQ-0612] | Jordan product and Lie bracket | Retraction and residual facts | [9](codex/09_toward_the_cosmos.md) |
| [DER-04] | Identical outputs on both slots | Two supplied models compared, one referent or two | [2](codex/02_distinction.md) |

## The bill

The Codex keeps one ledger of what it was given. The host substrate is constructive type theory [OWE-01]. The first mark is an inhabited off-diagonal pair [OWE-02]. Four structural admissions follow it: symmetric closure, composition, a retention bit and an additive cost target [OWE-03]. After the seal, the ways of letting the frozen beginning move again (more carriers, an indexed family of contexts, or step dynamics) are choices, not consequences [OWE-04]. The bridge from the pre-genesis diamond to the root is still open [OWE-05]. Every later chapter adds the debts its own rung incurs, and names them where they are used.

## What this Atlas does not claim

It does not claim that the universe is built this way, that any physical constant or law has been derived, or that any rung above the floor is complete. It claims only what its receipts hold: that certain statements have been checked in certain declared models, at a stated price, and that certain others are owed. The rest is story, and where it is story, it says so.

## Contents

1. [The Floor](codex/01_floor.md)
2. [Distinction](codex/02_distinction.md)
3. [Succession](codex/03_succession.md)
4. [Information](codex/04_information.md)
5. [Presentation](codex/05_presentation.md)
6. [Identity of presentations](codex/06_identity.md)
7. [Own language](codex/07_own_language.md)
8. [Obstruction geometry](codex/08_obstruction_geometry.md)
9. [Toward the cosmos: physics and quantum comparisons](codex/09_toward_the_cosmos.md)
10. [The ledger: receipts, authority and outside tools](codex/10_the_ledger.md)

<!-- receipts: generated by tools/atlas_receipts from dag/derivation_dag.json; do not edit below this line -->

## Receipts

Every node cited on this page, as `dag/derivation_dag.json` records it. Place is the node's position in the Codex spine (`dag/codex_spine.json`). These are evidence pointers: they say where each node's statement, Lean file, verification receipt and derivation paper are kept. The table is generated mechanically and does not check that a sentence of the prose follows from the node it cites; that was checked by review, and where the review found the node's statement and its Lean file disagree, the prose says so. A Lean receipt records a checked statement in a supplied model; it is not a physical claim.

| Node | Bucket | Place | Title | Lean | Receipt | Paper |
| --- | --- | --- | --- | --- | --- | --- |
| DER-04 | DERIVED | Distinction | Mirror Non-Identification and Internal-vs-External Asymmetry | [MirrorNonIdentification](../lean4/MirrorNonIdentification.lean) | [receipt](../docs/mirror_non_identification_verification.json) | [paper](../dag/derivations/01_pregenesis/der_04_n11_mirror_non_identification.md) |
| DER-10 | DERIVED | Succession | Exact 16/1024 Two-Step Retaining Laws, 4/1024 Drift-Free Law, and Multi-Step Idle Drift (OQ-03 / RT-02) | [RetentionAndRefusal](../lean4/RetentionAndRefusal.lean) | [receipt](../docs/retention_and_refusal_verification.json) | [paper](../dag/derivations/01_pregenesis/der_10_oq_03_rt_02_memory_packet_16_of_1024.md) |
| DER-15 | DERIVED | Identity of presentations | Off-Diagonal Fixed-Pair Criterion for Natural Sections and Twisted Holonomy Obstruction (RT-07 / RT-08) | [LocalGlobalObstruction](../lean4/LocalGlobalObstruction.lean) | [receipt](../docs/local_global_obstruction_verification.json) | [paper](../dag/derivations/01_pregenesis/der_15_rt_07_rt_08_natural_section_and_holonomy.md) |
| DER-16 | DERIVED | Own language | Six-Guard Constitutional Self-Description, Class-Relative Uniqueness over the 64-Descriptor Six-Probe Class, and Conservative Retract | [InternalMetatheory](../lean4/InternalMetatheory.lean) | [receipt](../docs/internal_metatheory_verification.json) | [paper](../dag/derivations/01_pregenesis/der_16_wdp_ch03_constitutional_initiality_and_retract.md) |
| DER-18 | DERIVED | Succession | Monotonic Cumulative Measure and Strict No-Return Law | [InternalMetatheory](../lean4/InternalMetatheory.lean) | [receipt](../docs/internal_metatheory_verification.json) | [paper](../dag/derivations/01_pregenesis/der_18_wdp_ch06_monotonic_no_return.md) |
| DER-35 | DERIVED | Succession | Witnessed-Difference Relational Retention, Greatest Bisimulation Quotient, Descending Refinement Stabilization, and Reachability Acyclicity | [RelationalRetention](../lean4/WitnessedDifference/RelationalRetention.lean) | [receipt](../docs/wdp_relational_retention_verification.json) | [paper](../dag/derivations/06_wdp/der_35_wdp_relational_retention_bisimulation_and_acyclic_reachability.md) |
| DER-39 | DERIVED | Presentation | Witnessed-Difference Finite-Word Behavioral Equivalence, Bounded Refinement Stabilization, and Coarsest Observable Quotient | [BehavioralQuotient](../lean4/WitnessedDifference/BehavioralQuotient.lean) | [receipt](../docs/wdp_behavioral_quotient_verification.json) | [paper](../dag/derivations/06_wdp/der_39_wdp_behavioral_quotient_finite_words.md) |
| DER-40 | DERIVED | Presentation | Witnessed-Difference Relation-Coarsening Reflection: Congruence Completion Initiality and Reflecting-Unit Obstruction | [ContextReflection](../lean4/WitnessedDifference/ContextReflection.lean) | [receipt](../docs/wdp_context_reflection_verification.json) | [paper](../dag/derivations/06_wdp/der_40_wdp_context_reflection_kernel_refinement.md) |
| DER-41 | DERIVED | Presentation | Witnessed-Difference Faithful Representation: Transported Soundness, Coverage-Relative Search Completeness, and Guarded Reentry Budget | [FaithfulRepresentation](../lean4/WitnessedDifference/FaithfulRepresentation.lean) | [receipt](../docs/wdp_faithful_representation_verification.json) | [paper](../dag/derivations/06_wdp/der_41_wdp_faithful_representation_profile_injectivity.md) |
| DER-48 | DERIVED | Obstruction geometry | Witnessed-Difference Sparse Chain Transport, Column/Row L1-Linfinity Operator Norm Bounds, and Submultiplicative Composition | [SparseChainTransportBounds](../lean4/WitnessedDifference/SparseChainTransportBounds.lean) | [receipt](../docs/wdp_sparse_chain_transport_bounds_verification.json) | [paper](../dag/derivations/06_wdp/der_48_wdp_sparse_chain_transport_operator_bounds.md) |
| DER-51 | DERIVED | Obstruction geometry | Witnessed-Difference Repair Quotient Q^1 = C^1 / im(d0), First Cohomology H^1 = ker(kappa), Exact Sequence 0 -> H^1 -> Q^1 -> im(d1) -> 0, Weak/Strong L1-Linfinity Duality, and Filled-Triangle Operator Norm | [Obstruction](../lean4/WitnessedDifference/Obstruction.lean) | [receipt](../docs/wdp_obstruction_verification.json) | [paper](../dag/derivations/06_wdp/der_51_wdp_obstruction_cohomology_and_weak_strong_duality.md) |
| DER-52 | DERIVED | Information | Constructive Section-Backed and Quotient-Level Decoder Equivalence, Cleared-Denominator Readout Bounds, and 3-Window Overlap Frustration | [LocalCompatibility](../lean4/WitnessedDifference/LocalCompatibility.lean) | [receipt](../docs/wdp_local_compatibility_verification.json) | [paper](../dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md) |
| DER-60 | DERIVED | Succession | Cancellative Commutative Monoid Grothendieck Group Completion and Independent-Subsystem Tensor Costs | [AdditiveTensorCompletion](../lean4/WitnessedDifference/AdditiveTensorCompletion.lean) | [receipt](../docs/wdp_additive_tensor_completion_verification.json) | [paper](../dag/derivations/06_wdp/der_60_wdp_additive_tensor_completion_and_grothendieck_factorization.md) |
| DER-67 | DERIVED | Presentation | Constructive Dyadic Refinement Towers, Binary Restriction Fibers, and Compatible Projective Cochains | [DyadicPresentation](../lean4/WitnessedDifference/DyadicPresentation.lean) | [receipt](../docs/wdp_dyadic_presentation_verification.json) | [paper](../dag/derivations/06_wdp/der_67_wdp_dyadic_presentation_and_refinement_tower_projective_limits.md) |
| DER-76 | DERIVED | Information | Bare Counting with Disjoint Additivity Forces an l1 Cost on a Declared Window | [CountingCost](../lean4/WitnessedDifference/CountingCost.lean) | [receipt](../docs/wdp_counting_cost_verification.json) | [paper](../dag/derivations/06_wdp/der_76_wdp_counting_cost_forced_declared_window.md) |
| DER-89 | DERIVED | Presentation | Constructive Newman Lemma, Equivalence-Joinability Coincidence, and Normal-Form Quotient | [LocalToGlobalConfluence](../lean4/WitnessedDifference/LocalToGlobalConfluence.lean) | [receipt](../docs/wdp_local_to_global_confluence_verification.json) |  |
| DER-90 | DERIVED | Distinction | Apartness Schema Prices: Cotransitivity is WLEM, Stability is DNE, Locatedness Implies WLEM | [ApartnessSchemaPrices](../lean4/WitnessedDifference/ApartnessSchemaPrices.lean) | [receipt](../docs/wdp_apartness_schema_prices_verification.json) |  |
| DER-102 | DERIVED | Floor | Pointed Initiality: Unique Maps from the Oriented Two-Point Witness | [PointedInitiality](../lean4/WitnessedDifference/PointedInitiality.lean) | [receipt](../docs/wdp_pointed_initiality_verification.json) |  |
| DER-103 | DERIVED | Distinction | Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells | [NineReadings](../lean4/WitnessedDifference/NineReadings.lean) | [receipt](../docs/wdp_nine_readings_verification.json) |  |
| DER-105 | DERIVED | Identity of presentations | Regime4 Renaming, Iso4 Symmetry and Transitivity, and Collapse and Separability Transport | [Regime4Renaming](../lean4/Regime4Renaming.lean) | [receipt](../docs/regime4_renaming_verification.json) |  |
| DER-108 | DERIVED | Own language | Generic Fixed-Point-Free Diagonal (diagFlip) with Bool and Fin c Non-Surjectivity | [DiagonalFlip](../lean4/WitnessedDifference/DiagonalFlip.lean) | [receipt](../docs/wdp_diagonal_flip_verification.json) |  |
| DER-122 | DERIVED | Information | Probe Acquisition: Exact n(n-1)/2 Worst-Case Cost, Lower Bound and Complete-Table Sufficiency | [ProbeAcquisition](../lean4/WitnessedDifference/ProbeAcquisition.lean) | [receipt](../docs/wdp_probe_acquisition_verification.json) |  |
| DER-132 | DERIVED | Identity of presentations | Many-Object Natural Sections: Walk Transport, Forest Generator Criterion and Holonomy Criterion with Hop Fixtures | [NaturalSectionHolonomy](../lean4/WitnessedDifference/NaturalSectionHolonomy.lean) | [receipt](../docs/wdp_natural_section_holonomy_verification.json) |  |
| DER-149 | DERIVED | Succession | Additions-Only Reachability Is Containment, With Unique Length and No Return | [AdditiveReachContainment](../lean4/WitnessedDifference/AdditiveReachContainment.lean) | [receipt](../docs/wdp_additive_reach_containment_verification.json) |  |
| DER-182 | DERIVED | Own language | Word Rewriting over Admitted Marks: One Step, Reach, Contexts | [Rewriting](../lean4/Computation/Rewriting.lean) | [receipt](../docs/computation_rewriting_verification.json) | [paper](../dag/derivations/07_computation/der_182_rewriting.md) |
| DER-183 | DERIVED | Distinction | Boole from the Primitive Difference: Two-Slot Carrier as Bool, Shannon Expansion, NAND Completeness and the Reversible Embedding | [BooleFromDifference](../lean4/Computation/BooleFromDifference.lean) | [receipt](../docs/computation_boole_from_difference_verification.json) | [paper](../dag/derivations/07_computation/der_183_boole_from_difference.md) |
| DER-184 | DERIVED | Information | Binary Coding of Marks: Injective Word Codes and the Exact Fixed Width N <= 2^w | [BinaryCoding](../lean4/Computation/BinaryCoding.lean) | [receipt](../docs/computation_binary_coding_verification.json) | [paper](../dag/derivations/07_computation/der_184_binary_coding.md) |
| DER-185 | DERIVED | Information | Shannon Circuit Counting: Fewer NAND Circuits Than Truth Tables Leaves a Function Uncomputed | [CircuitCounting](../lean4/Computation/CircuitCounting.lean) | [receipt](../docs/computation_circuit_counting_verification.json) | [paper](../dag/derivations/07_computation/der_185_circuit_counting.md) |
| DER-187 | DERIVED | Own language | Turing Machines by Word Rewriting: TM0 Step Simulation Both Ways, Halting as Irreducible Reach, Finite Rule List and the Right-Runner | [TuringRewriting](../lean4/Computation/TuringRewriting.lean) | [receipt](../docs/computation_turing_rewriting_verification.json) | [paper](../dag/derivations/07_computation/der_187_turing_rewriting.md) |
| DER-188 | DERIVED (conditional) | Own language | Diagonal Halting Obstruction for Declared Program Systems, Class-Relative Transport, and the Normal-Form Reach Bridge | [DiagonalHalting](../lean4/Computation/DiagonalHalting.lean) | [receipt](../docs/computation_diagonal_halting_verification.json) | [paper](../dag/derivations/07_computation/der_188_diagonal_halting.md) |
| DER-256 | DERIVED | Identity of presentations | Finite Groupoid Coordinates: Hom(x, y) in Bijection with Aut(root), Compatible with Identity, Composition and Inverse | [GroupoidCoordinates](../lean4/WitnessedDifference/GroupoidCoordinates.lean) | [receipt](../docs/wdp_groupoid_coordinates_verification.json) |  |
| DER-330 | DERIVED | Distinction | Characters of the Two-Point Exchange: Exactly Trivial and Sign; the Sign Follows Only from Supplied Nontriviality, and Relative Labels Need a Basepoint | [ExchangeSignCharacter](../lean4/WitnessedDifference/ExchangeSignCharacter.lean) | [receipt](../docs/wdp_exchange_sign_character_verification.json) |  |
| DER-331 | DERIVED | Floor | The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends | [PointingFloor](../lean4/WitnessedDifference/PointingFloor.lean) | [receipt](../docs/wdp_pointing_floor_verification.json) |  |
| DER-333 | DERIVED | Floor | The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open | [Beginning](../lean4/WitnessedDifference/Beginning.lean) | [receipt](../docs/wdp_beginning_verification.json) |  |
| DER-335 | DERIVED | Floor | Morphism Classes and Initiality: Which of 32 Classes of Maps Leave a Two-Element Pointed Candidate with Exactly One Map into Every Object | [MorphismClasses](../lean4/WitnessedDifference/MorphismClasses.lean) | [receipt](../docs/wdp_morphism_classes_verification.json) |  |
| TFQ-0003 | DERIVED | Obstruction geometry | Finite Obstruction Calculus On A Declared Carrier | [ZeroGap](../lean4/ProjectionObstruction/DualWitness/ZeroGap.lean) | [receipt](../docs/po_dual_witness_zero_gap_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0003_finite_obstruction_calculus_on_a_declared_carrier.md) |
| TFQ-0566 | DERIVED | Replay, ledgers and syntheses | Wdp Bridge O01 Carrier Cut Genesis | [WdpBatch6](../lean4/WitnessedDifference/WdpBatch6.lean) | [receipt](../docs/wdp_batch6_verification.json) | [paper](../dag/derivations/06_wdp/tfq_0566_wdp_bridge_o01_carrier_cut_genesis.md) |
| TFQ-0606 | DERIVED | Physics and quantum comparisons | Po033 Certified Adaptive Quantum Dynamics | [Core](../lean4/ProjectionObstruction/CAQD/Core.lean) | [receipt](../docs/po_caqd_core_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0606_po033_certified_adaptive_quantum_dynamics.md) |
| TFQ-0610 | DERIVED | Physics and quantum comparisons | Po000 Tdvp Duhamel Lieb Robinson Bound | [Duhamel](../lean4/ProjectionObstruction/CAQD/Duhamel.lean) | [receipt](../docs/po_caqd_duhamel_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0610_po000_tdvp_duhamel_lieb_robinson_bound.md) |
| TFQ-0611 | DERIVED | Physics and quantum comparisons | Po000 Graph State Minimax Visibility Gap | [SheafContextuality](../lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean) | [receipt](../docs/po_presheaf_sheaf_contextuality_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0611_po000_graph_state_minimax_visibility_gap.md) |
| TFQ-0612 | DERIVED | Physics and quantum comparisons | Po000 Jordan Lie Algebra And Trace Geometry | [ProjectionFactor](../lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean) | [receipt](../docs/po_factorization_projection_factor_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0612_po000_jordan_lie_algebra_and_trace_geometry.md) |
| OWE-01 | OWED | Floor | Constructive Type-Theoretic Host Substrate (S0) |  |  |  |
| OWE-02 | OWED | Floor | Inhabited Off-Diagonal Mark Witness (S1) | [TorsorAndOperations](../lean4/TorsorAndOperations.lean) | [receipt](../docs/torsor_and_operations_verification.json) |  |
| OWE-03 | OWED | Distinction | Symmetry Extension, Composition Law, Retention Axis, and Cost Target Admissions (S2-S5) |  |  |  |
| OWE-04 | OWED | Succession | Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3) |  |  |  |
| OWE-05 | OWED | Floor | Pre-Genesis Diamond-to-Root Bridge Obligation |  |  |  |
| OWE-07 | OWED | Succession | Operational Internal Witness Acquisition and Endogenous Rule Invocation (N21) |  |  |  |
| OWE-10 | OWED | Presentation | Profile Preorder, Unconditional Closure, and Continuum Completeness Bridge (N23, N25, N26) |  |  |  |
| OWE-13 | OWED | Succession | Endogenous Non-Supplied Multi-Round Rule Acquisition and Repair Persistence (N22) |  |  |  |
| OWE-30 | OWED | Identity of presentations | Record-level laws on presentation isomorphisms: equality of PresIso records for refl, symm and trans |  |  |  |
| OWE-44 | OWED | Distinction | The four implications into the located reading Bl of the nine readings, in core logic |  |  |  |
| OWE-54 | OWED | Own language | Turing step counts satisfy the declared cost-model laws with polynomial overhead |  |  |  |
| OWE-55 | OWED | Own language | A fixed interpreter machine in the rewriting model (host import) |  |  |  |
| OWE-56 | OWED | Own language | Unbounded fresh-mark supply for unbounded computation (host admission) |  |  |  |
| OWE-59 | OWED | Information | Shannon entropy and the coding theorems need a real-number host |  |  |  |
| IMG-04 | IMAGINED | Physics and quantum comparisons | Finite Quantum Mechanics: Born Rule, Finite Gleason Frame, and CPTP Channels |  |  |  |
| IMG-10 | IMAGINED | Own language | Self-Hosting Cosmos Internal Mathematics, Proof Checker, and Reflective Closure |  |  |  |
