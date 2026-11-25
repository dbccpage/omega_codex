# prose bundle for loose/atlas/archive/GENESIS.md

Part 1. Unique sources: 1.

## `atlas/archive/GENESIS.md`

- original: `atlas/archive/GENESIS.md`
- sha256: `1e33eef95528d1cb1d0b46b1df1fe8066a37c4668d43e8676072fc66895d0982`
- words: 4393

```markdown
# Genesis: the Omega Codex told from the first mark upward

*A story of the cosmos in which every step carries its receipt, and every debt is written where it was incurred.*

This page opens the Atlas story of the Omega Codex. It tells, in prose and mathematics, how far the Codex climbs from a single mark toward a language of its own, and what it has borrowed on the way. The ten chapters under [`atlas/codex/`](codex/) follow the seven rungs of the Codex spine ([`docs/codex_spine.md`](../docs/codex_spine.md)) and then the bands of work that sit beside the ladder. The [cosmos map](https://claude.ai/artifact/7d5sPbFByjknzmkdcT5z4f) draws the same ground as a picture: one tile per node, rung by rung.

## How to read the receipts

Every sentence that asserts a result names the node of the derivation graph ([`dag/derivation_dag.json`](../dag/derivation_dag.json)) that holds it, in square brackets: [DER-333] for a derived node, [OWE-02] for an owed one, [IMG-10] for an imagined one. At the foot of each chapter a receipts table, generated from the graph by [`tools/atlas_receipts`](../tools/atlas_receipts/src/main.rs), gives each cited node's bucket, its place on the spine, its Lean file, its verification receipt and its derivation paper. Running `cargo run --offline --manifest-path tools/atlas_receipts/Cargo.toml -- --root . --check` fails if any page cites a node the graph does not have, if a table has drifted from the graph, or if a page of the declared inventory (this page and the chapters listed under Contents) is missing.

The tables are evidence pointers, not entailment checks. They say where a node's statement, proof and receipt are kept; they do not show that a sentence follows from the node it cites. That was checked by review against the node statements and, where a sentence uses a definition, against the Lean file. Where the review found a node's statement and its own Lean file disagreeing, the chapter says so; the cases are listed below under "Gaps in the evidence".

The integrated graph sorts its 526 nodes into three buckets: 439 DERIVED, 77 OWED and 10 IMAGINED.

- **DERIVED** nodes are statements checked in constructive Lean 4 (no `sorry`, no `Classical.choice`) or by finite checks, in a model the node declares. The finite checks are now Rust; some older nodes were first checked by Python scripts, and those historical runs are not counted as Rust runs. Some are **conditional**: checked, but with a premise that is an owed node, which the chapter then names.
- **OWED** nodes are debts. Some are admissions supplied on purpose and priced, such as the host logic itself [OWE-01]. Proof obligations record either an open question or the checked result that discharged it.
- **IMAGINED** nodes are planned stages. They are named so that the plan is visible; nothing in this Atlas treats them as results.

Three habits run through every chapter, and they are the point of the exercise.

1. A receipt is a checked statement in a supplied model. Most are formal distinctions or structural obstructions; a few nodes declare themselves operational specifications of a procedure, and the chapters say which. None is a performed witnessing of anything in the world. Where a chapter borrows a word from physics, it is because a node makes a comparison with a known theory, and the chapter says so.
2. A minimum or a lower bound is stated with its task, its comparison class and its cost measure, as the node states it.
3. Where the story needs a gloss that no node states, the text marks it as a reading.

## The story in brief

**1. The Floor.** Two-ness is still supplied. Within three explicitly declared comparison classes, maps and the listed host type formers do not create the required supply [DER-401]; a host-wide assertion remains open [OWE-201]. Extracting the pointing of a single-edge relation as data has a unique-choice price, while a one-occurrence quiver or enumerated Boolean table supplies it directly [DER-402]. The unordered symmetric-pair version remains open [OWE-202]. See [Chapter 1](codex/01_floor.md).

**2. Distinction.** Each of the four cells into the located reading is now related in Lean to Boolean comprehension, and the locatedness schema is related to the weak law plus unique choice into Bool [DER-400]. This prices the principles; it does not establish their provability, refutability or independence in Lean core without choice [OWE-200, OWE-44]. The above-point Horn converse is now carried on every carrier without decidable equality [DER-403]; the older obligation [OWE-45] remains in the ledger without an automatic bucket promotion. The rung status is met with the price of excluded middle stated, not a claim that all these principles hold in the constructive host. See [Chapter 2](codex/02_distinction.md).

**3. Succession.** A supplied pointed-step structure is characterised by injectivity, a fresh origin and minimality; the composition law and counting are recovered under those clauses [DER-500]. Host Nat/List remain in use: neither an internally supplied step nor host-free naturals are obtained [OWE-07, OWE-250], and abstract recursion/sum as data functions remain open [OWE-251]. The original list-based cost-bound formulation [OWE-41] has a built counterexample at clearedRev [DER-503]; a replacement formulation stays open. The arbitrary integer sum-division axiom in [TFQ-0689] has no carrier with at least two elements. Its Rust artifact is an assumption diagnostic, not an instantiated multi-element sum theorem. A supplied per-step cost sums to the path action. Relabelling preserves the pairing when paths are pushed forward and costs pulled back. With natural-number costs, the path phase is a power of the supplied unit phase. The integers 1 and -1 give the constant and parity phases, respectively [DER-343]. Given the amplitude carrier [OWE-118], a list of middle configurations, and a one-step kernel, the amplitude sums the weights of the paths generated by the list. Each occurrence contributes, and the composition law sums over the declared cut [DER-344]. For odd periods, the quadratic sum factors through the stationary midpoint. At period four, two endpoint pairs give zero and a nonzero amplitude, respectively [DER-345]. The quadratic middle sum also factors for any integer coefficient satisfying the declared divisibility condition, with a nonzero Eisenstein example at period three [DER-347]. When a relabelling with an inverse keeps every step cost, a middle configuration is stationary for it exactly when the step in and the step out carry the same charge, so the charge is the same on every step of a path with stationary interior [DER-348]. See [Chapter 3](codex/03_succession.md).

**4. Information.** Kraft inequality, its canonical-code converse and unique decoding with nonempty codewords are carried [DER-501]. For positive integer source counts, the single-shot/known-symbol-count bound is n^n <= 2^(sum n_i*l_i) * product n_i^n_i, with Shannon lengths attaining the strict factor-2^n bound [DER-502]. The singleton empty code is allowed for that bound; an arbitrary-length stream needs the nonempty-codeword condition. Codebook, framing, externally supplied counts and encoder/decoder execution costs are excluded. Real entropy, block asymptotics, Huffman optimality, McMillan and channel coding remain open [OWE-59]. The integer normalisation claim [TFQ-0552] is qualified by its dependency on the unsupported multi-element division axiom [TFQ-0689]. See [Chapter 4](codex/04_information.md).

**5. Presentation.** A shared presentation/compression/emission definition and adapters now connect the declared routes [DER-600]. For finite presentations with n and m states, a supplied finite exhaustive context list and decidable readout equality, the product-table procedure decides the stated sameness relation. The proved formulas price abstract readout comparisons and supplied lookup budgets; they are not Lean runtime theorems. Its Rust mirror agrees with brute-force word comparison on 37,380 declared presentation/start cases: (n,m)=(1,1),(1,2),(2,2) over two contexts, and (3,2) over one context, with Boolean readouts. The rung is met for this finite class; infinite presentations and the admitted completion/limit bridges remain outside that result [OWE-10]. The active claim [TFQ-0571] uses supplied natural-number dimension and rank hypotheses, with attainment assumed for its observer formula. The supported observer expression uses dim(R intersect B_1), not the historical unsupported dim(R + B_1) expression; optimal completion existence is not proved. See [Chapter 5](codex/05_presentation.md).

**6. Identity of presentations.** The record-level associativity, unit and inverse laws of PresIso, and the failure of the pair map to determine its record, are now carried [DER-700]. Isomorphic presentations are identified in the quotient, while the untruncated form using Lean equality holds exactly at rigid presentations [DER-701]. Nontrivial automorphisms exhibit a limit of that host identity type; they are not a general obstruction for the Codex. A host with univalent identity types remains an explicitly open track [OWE-350]. Declared heterogeneous families and compatible arrow equations have closures that preserve naturality, and free closure preserves closed-walk actions [DER-360]. When component representatives and routes are supplied, loop-fixed values extend uniquely. The unrestricted version implies weak excluded middle [DER-361, OWE-28]. See [Chapter 6](codex/06_identity.md).

**7. Own language.** A Boolean certificate checker is sound and complete for the declared word-rewriting reach relation [DER-702], and rules, certificates and whole inputs are encoded and decoded as words over marks [DER-703]. The Rust implementation refuses unsupported fixed-width marks rather than wrapping them, and its bounded census covers 119 rule systems and 15 starts. It is an external Rust implementation, with a Lean correctness statement; a Codex rule-system implementation, other judgment checkers and the engine remain missing [IMG-10]. R7 remains not met. See [Chapter 7](codex/07_own_language.md).

**Off the ladder.** Three chapters cover the work the spine has not yet placed on a rung. [Chapter 8](codex/08_obstruction_geometry.md) is the geometry of obstruction: cochains, coboundaries, the repair quotient and its first cohomology [DER-51], and the three-window parity cycle that is satisfiable on every window and on every overlap yet has no global section [DER-52]. [Chapter 9](codex/09_toward_the_cosmos.md) gathers the comparisons with physics and quantum theory, finite models in declared carriers, together with the planned stages that would carry the story further [IMG-04]; under the direction of 2026-11-12 these are targets to recover later, not foundations. [Chapter 10](codex/10_the_ledger.md) holds the records about the work itself: audits, replays, authority boundaries and outside tools.

## Where the story stands

| Rung | Exit test | Status on the spine |
| --- | --- | --- |
| 1. Floor | The beginning is one object with a bill of what was supplied, and no smaller bill is known. | Met, with two-ness borrowed from the host |
| 2. Distinction | Boolean logic recovered from the difference, with the price of excluded middle stated. | Met with priced excluded middle |
| 3. Succession | Counting and the naturals recovered from succession, with the composition law priced. | Partly met |
| 4. Information | Shannon's source coding bound recovered in the Codex's terms. | Partly met |
| 5. Presentation | For two presentations of one thing, sameness decided or its price stated. | Met for the declared finite class |
| 6. Identity of presentations | A univalence statement for finite presentations, or a recorded obstruction to one. | Partly met |
| 7. Own language | The Omega engine builds from the Codex alone. | Not met |

These statuses and counts follow the integrated spine after PRs #73–#77. The new results are cited above with their scope. Receipt-table checks validate references and generated tables; they do not establish mathematical entailment or close the remaining obligations.

## Gaps in the evidence

In each case below, a node's statement says more than, or something other than, what its own Lean file or the theorems recorded with it carry. Historical statements remain available in Git and in the recorded qualifications. The chapters report the actual evidence. The fixed-pair correction for rung 6 is now integrated; the other listed historical claim gaps remain explicitly qualified.

| Node | What the statement says | What the recorded evidence carries | Chapter |
| --- | --- | --- | --- |
| [DER-132] (historical spine shorthand, now corrected) | Natural section iff trivial holonomy (earlier wording) | A pair fixed by every closed walk (constant roots) or the generator condition; trivial holonomy is not the criterion | [6](codex/06_identity.md) |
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

## Roads tried and not needed

The external-witness side branch [DER-337, OWE-117] studies an admitted licence relation. An asserted licence, SelD, irreflexivity and the no-both-orientations law force three distinct places; the two-place Codex relation remains initial in its own comparison class. The side branch changes no rung status and makes no claim about witness before distinction.

<!-- receipts: generated by tools/atlas_receipts from dag/derivation_dag.json; do not edit below this line -->

## Receipts

Every node cited on this page, as `dag/derivation_dag.json` records it. Place is the node's position in the Codex spine (`dag/codex_spine.json`). These are evidence pointers: they say where each node's statement, Lean file, verification receipt and derivation paper are kept. The table is generated mechanically and does not check that a sentence of the prose follows from the node it cites; that was checked by review, and where the review found the node's statement and its Lean file disagree, the prose says so. A Lean receipt records a checked statement in a supplied model; it is not a physical claim.

| Node | Bucket | Place | Title | Lean | Receipt | Paper |
| --- | --- | --- | --- | --- | --- | --- |
| DER-04 | DERIVED | Distinction | Mirror Non-Identification and Internal-vs-External Asymmetry | [MirrorNonIdentification](../lean4/MirrorNonIdentification.lean) | [receipt](../docs/mirror_non_identification_verification.json) | [paper](../dag/derivations/01_pregenesis/der_04_n11_mirror_non_identification.md) |
| DER-10 | DERIVED | Succession | Exact 16/1024 Two-Step Retaining Laws, 4/1024 Drift-Free Law, and Multi-Step Idle Drift (OQ-03 / RT-02) | [RetentionAndRefusal](../lean4/RetentionAndRefusal.lean) | [receipt](../docs/retention_and_refusal_verification.json) | [paper](../dag/derivations/01_pregenesis/der_10_oq_03_rt_02_memory_packet_16_of_1024.md) |
| DER-48 | DERIVED | Obstruction geometry | Witnessed-Difference Sparse Chain Transport, Column/Row L1-Linfinity Operator Norm Bounds, and Submultiplicative Composition | [SparseChainTransportBounds](../lean4/WitnessedDifference/SparseChainTransportBounds.lean) | [receipt](../docs/wdp_sparse_chain_transport_bounds_verification.json) | [paper](../dag/derivations/06_wdp/der_48_wdp_sparse_chain_transport_operator_bounds.md) |
| DER-51 | DERIVED | Obstruction geometry | Witnessed-Difference Repair Quotient Q^1 = C^1 / im(d0), First Cohomology H^1 = ker(kappa), Exact Sequence 0 -> H^1 -> Q^1 -> im(d1) -> 0, Weak/Strong L1-Linfinity Duality, and Filled-Triangle Operator Norm | [Obstruction](../lean4/WitnessedDifference/Obstruction.lean) | [receipt](../docs/wdp_obstruction_verification.json) | [paper](../dag/derivations/06_wdp/der_51_wdp_obstruction_cohomology_and_weak_strong_duality.md) |
| DER-52 | DERIVED | Information | Constructive Section-Backed and Quotient-Level Decoder Equivalence, Cleared-Denominator Readout Bounds, and 3-Window Overlap Frustration | [LocalCompatibility](../lean4/WitnessedDifference/LocalCompatibility.lean) | [receipt](../docs/wdp_local_compatibility_verification.json) | [paper](../dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md) |
| DER-67 | DERIVED | Presentation | Constructive Dyadic Refinement Towers, Binary Restriction Fibers, and Compatible Projective Cochains | [DyadicPresentation](../lean4/WitnessedDifference/DyadicPresentation.lean) | [receipt](../docs/wdp_dyadic_presentation_verification.json) | [paper](../dag/derivations/06_wdp/der_67_wdp_dyadic_presentation_and_refinement_tower_projective_limits.md) |
| DER-132 | DERIVED | Identity of presentations | Many-Object Natural Sections: Walk Transport, Forest Generator Criterion and Holonomy Criterion with Hop Fixtures | [NaturalSectionHolonomy](../lean4/WitnessedDifference/NaturalSectionHolonomy.lean) | [receipt](../docs/wdp_natural_section_holonomy_verification.json) |  |
| DER-333 | DERIVED | Floor | The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open | [Beginning](../lean4/WitnessedDifference/Beginning.lean) | [receipt](../docs/wdp_beginning_verification.json) | [paper](../dag/derivations/01_pregenesis/der_333_beginning_one_occurrence_unglued_ends.md) |
| DER-337 | DERIVED | Roads tried and not needed | The External Witness as a Side Branch: Given an Asserted Licence, SelD, Irreflexivity and the No-Both-Orientations Law Need Three Places; Two-Point Carriers Are Excluded from That Licensed Class While d2 Stays Initial in Its Own; Inside the Licensed Class the Triad Is Initial Once the Licensor Is Pointed | [ExternalWitness](../lean4/WitnessedDifference/ExternalWitness.lean) | [receipt](../docs/wdp_external_witness_verification.json) |  |
| DER-343 | DERIVED | Succession | Action on Finite Paths: Relabelling Preserves Pairing, Additive Values Sum Step Costs, and Integer Phases of Positive Period Give Constant or Parity Readouts | [PathAction](../lean4/WitnessedDifference/PathAction.lean) | [receipt](../docs/wdp_path_action_verification.json) | [paper](../dag/derivations/08_succession/der_343_path_action_pairing_additivity_phase.md) |
| DER-344 | DERIVED | Succession | Finite Path Sums: Composition over a Supplied List of Middle Configurations and a Noncancelling Two-Configuration Sign Fixture | [PathSum](../lean4/WitnessedDifference/PathSum.lean) | [receipt](../docs/wdp_path_sum_verification.json) | [paper](../dag/derivations/08_succession/der_344_path_sum_composition.md) |
| DER-345 | DERIVED | Succession | Reindexing, gauge covariance, and quadratic composition of finite path sums | [PathSumExtensions](../lean4/WitnessedDifference/PathSumExtensions.lean) | [receipt](../docs/wdp_path_sum_extensions_verification.json) |  |
| DER-347 | DERIVED | Succession | The Middle Sum for the Quadratic Cost: When the Number of Units to the Turn Divides 2a(2v - 1) for Some Integer v, the Sum over One Middle Configuration Is a Phase of the Ends Times a Factor That Does Not Depend on the Ends; This Covers Every Odd Number of Units and Two Units, and Fails at Four | [QuadraticPathSum](../lean4/WitnessedDifference/QuadraticPathSum.lean) | [receipt](../docs/wdp_quadratic_path_sum_verification.json) | [paper](../dag/derivations/08_succession/der_347_quadratic_middle_sum.md) |
| DER-348 | DERIVED | Succession | A Finite Noether Statement for One Relabelling: When a Relabelling with an Inverse Keeps Every Step Cost, a Middle Configuration Is Stationary for It Exactly When the Charge of the Step In Equals the Charge of the Step Out, so the Charge Is the Same on Every Step of a Path with Stationary Interior; for the Quadratic Cost and the Shift the Charge Is 4a Times the Step | [RelabelNoether](../lean4/WitnessedDifference/RelabelNoether.lean) | [receipt](../docs/wdp_relabel_noether_verification.json) | [paper](../dag/derivations/08_succession/der_348_relabel_noether.md) |
| DER-360 | DERIVED | Identity of presentations | Heterogeneous presentation families, compatible arrow equations, and loop actions | [FamilyRelations](../lean4/WitnessedDifference/FamilyRelations.lean) | [receipt](../docs/wdp_family_relations_verification.json) | [paper](../dag/derivations/08_spine/der_360_heterogeneous_family_closure_and_relations.md) |
| DER-361 | DERIVED | Identity of presentations | Unique componentwise gluing and a weak excluded middle lower bound | [ComponentHolonomy](../lean4/WitnessedDifference/ComponentHolonomy.lean) | [receipt](../docs/wdp_component_holonomy_verification.json) | [paper](../dag/derivations/08_spine/der_361_component_holonomy_and_weak_excluded_middle.md) |
| DER-400 | DERIVED | Distinction | Located Cell Prices: Each of the Four Cells into the Located Reading Is Boolean Comprehension, and the Locatedness Schema Is the Weak Law plus Unique Choice into Bool | [LocatedCellPrices](../lean4/WitnessedDifference/LocatedCellPrices.lean) | [receipt](../docs/wdp_located_cell_prices_verification.json) | [paper](../dag/derivations/06_wdp/der_400_located_cell_prices_boolean_comprehension.md) |
| DER-401 | DERIVED | Floor | Two-ness Supply: the Floor Supply Is an Embedded Host Bool, and Is Not Created by Maps, by Properties Kept along the Morphisms of DER-102, or by Unit, Empty, Product, Function, Subtype, Quotient and Dependent Formers | [TwonessSupply](../lean4/WitnessedDifference/TwonessSupply.lean) | [receipt](../docs/wdp_twoness_supply_verification.json) | [paper](../dag/derivations/06_wdp/der_401_twoness_supply_embedded_bool_three_classes.md) |
| DER-402 | DERIVED | Floor | Pointing Extraction: Producing the Pointing of a Single-Edge Relation as Data Is Unique Choice, and Costs Nothing from a One-Occurrence Quiver or an Enumerated Boolean Table | [PointingExtraction](../lean4/WitnessedDifference/PointingExtraction.lean) | [receipt](../docs/wdp_pointing_extraction_verification.json) | [paper](../dag/derivations/06_wdp/der_402_pointing_extraction_unique_choice.md) |
| DER-403 | DERIVED | Distinction | Horn Above-Point Converse on Every Carrier: Transfer above the Point Is Entailment of r x x -> x = y, without Decidable Equality | [HornAbovePointConverse](../lean4/WitnessedDifference/HornAbovePointConverse.lean) | [receipt](../docs/wdp_horn_above_point_converse_verification.json) | [paper](../dag/derivations/06_wdp/der_403_horn_above_point_converse_every_carrier.md) |
| DER-500 | DERIVED | Succession | Naturals Recovered from Succession: Three Priced Clauses, the Forced Composition Law, and Counting as the Count of Occurrences | [SuccessionNaturals](../lean4/WitnessedDifference/SuccessionNaturals.lean) | [receipt](../docs/wdp_succession_naturals_verification.json) | [paper](../dag/derivations/08_succession/der_500_naturals_from_succession.md) |
| DER-501 | DERIVED | Information | Kraft's Inequality for Prefix-Free Binary Codes, Its Converse by the Canonical Code, and Unique Decoding | [SourceCoding](../lean4/Computation/SourceCoding.lean) | [receipt](../docs/computation_source_coding_verification.json) | [paper](../dag/derivations/09_information/der_501_kraft_inequality.md) |
| DER-502 | DERIVED | Information | Single-Shot Source Coding over Integer Counts: n^n <= 2^(sum n_i l_i) * prod n_i^n_i for Prefix Codes, Met within One Bit per Symbol by Shannon Lengths | [SourceCoding](../lean4/Computation/SourceCoding.lean) | [receipt](../docs/computation_source_coding_verification.json) | [paper](../dag/derivations/09_information/der_502_integer_source_coding_bound.md) |
| DER-503 | DERIVED | Succession | OWE-41 as Worded on Listings Is Refuted: the Fixture clearedRev Meets Every Hypothesis and Misses the Cost Bound | [Owe41Counterexample](../lean4/WitnessedDifference/Owe41Counterexample.lean) | [receipt](../docs/wdp_owe41_counterexample_verification.json) |  |
| DER-600 | DERIVED | Presentation | One Definition of Presentation, Compression and Emission, with Sameness of Finite Presentations Decided and Priced | [Presentation](../lean4/OmegaCodex/Presentation.lean) | [receipt](../docs/omega_codex_presentation_verification.json) | [paper](../dag/derivations/06_wdp/der_600_codex_presentation_sameness_decided_and_priced.md) |
| DER-700 | DERIVED | Identity of presentations | Presentation Isomorphisms Are Fixed by Their Two Forward Maps; Associativity, Units and Inverses as Equalities of Records; the Pair Map Does Not Fix the Record | [PresentationIdentity](../lean4/WitnessedDifference/PresentationIdentity.lean) | [receipt](../docs/wdp_presentation_identity_verification.json) | [paper](../dag/derivations/08_spine/der_700_presentation_isomorphism_record_laws.md) |
| DER-701 | DERIVED | Identity of presentations | Univalence for Presentations Relative to the Host: Isomorphic Presentations Are Identified in the Quotient; with Lean's Equality the Untruncated Form Holds Exactly at Presentations with No Automorphism but the Identity | [PresentationIdentity](../lean4/WitnessedDifference/PresentationIdentity.lean) | [receipt](../docs/wdp_presentation_identity_verification.json) | [paper](../dag/derivations/08_spine/der_701_univalence_for_finite_presentations.md) |
| DER-702 | DERIVED | Own language | A Checker of the Codex's Own for Reach: Certificates of Moves, a Boolean Checker, Sound and Complete for Word Rewriting over Admitted Marks | [ReachCertificate](../lean4/Computation/ReachCertificate.lean) | [receipt](../docs/computation_reach_certificate_verification.json) | [paper](../dag/derivations/08_spine/der_702_reach_certificate_checker.md) |
| DER-703 | DERIVED | Own language | The Checker's Inputs Are Words over Marks: Rule Systems, Certificates and Whole Inputs Encoded with One Separator, Decoded Back, and Checked from One Word | [ReachCertificate](../lean4/Computation/ReachCertificate.lean) | [receipt](../docs/computation_reach_certificate_verification.json) | [paper](../dag/derivations/08_spine/der_703_checker_inputs_are_words.md) |
| TFQ-0003 | DERIVED | Obstruction geometry | Finite Obstruction Calculus On A Declared Carrier | [ZeroGap](../lean4/ProjectionObstruction/DualWitness/ZeroGap.lean) | [receipt](../docs/po_dual_witness_zero_gap_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0003_finite_obstruction_calculus_on_a_declared_carrier.md) |
| TFQ-0552 | DERIVED | Information | Finite Valuations and Normalized Multiplicity Bounds | [Probability](../lean4/WitnessedDifference/Probability.lean) | [receipt](../docs/wdp_probability_verification.json) | [paper](../dag/derivations/06_wdp/tfq_0552_wdp_finite_valuations.md) |
| TFQ-0566 | DERIVED | Replay, ledgers and syntheses | Wdp Bridge O01 Carrier Cut Genesis | [WdpBatch6](../lean4/WitnessedDifference/WdpBatch6.lean) | [receipt](../docs/wdp_batch6_verification.json) | [paper](../dag/derivations/06_wdp/tfq_0566_wdp_bridge_o01_carrier_cut_genesis.md) |
| TFQ-0571 | DERIVED | Presentation | Wdp Out 1 Sharp Observer Completion | [WdpBatch2](../lean4/WitnessedDifference/WdpBatch2.lean) | [receipt](../docs/wdp_batch2_verification.json) | [paper](../dag/derivations/06_wdp/tfq_0571_wdp_out_1_sharp_observer_completion.md) |
| TFQ-0606 | DERIVED | Physics and quantum comparisons | Po033 Certified Adaptive Quantum Dynamics | [Core](../lean4/ProjectionObstruction/CAQD/Core.lean) | [receipt](../docs/po_caqd_core_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0606_po033_certified_adaptive_quantum_dynamics.md) |
| TFQ-0610 | DERIVED | Physics and quantum comparisons | Po000 Tdvp Duhamel Lieb Robinson Bound | [Duhamel](../lean4/ProjectionObstruction/CAQD/Duhamel.lean) | [receipt](../docs/po_caqd_duhamel_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0610_po000_tdvp_duhamel_lieb_robinson_bound.md) |
| TFQ-0611 | DERIVED | Physics and quantum comparisons | Po000 Graph State Minimax Visibility Gap | [SheafContextuality](../lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean) | [receipt](../docs/po_presheaf_sheaf_contextuality_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0611_po000_graph_state_minimax_visibility_gap.md) |
| TFQ-0612 | DERIVED | Physics and quantum comparisons | Po000 Jordan Lie Algebra And Trace Geometry | [ProjectionFactor](../lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean) | [receipt](../docs/po_factorization_projection_factor_verification.json) | [paper](../dag/derivations/03_finite_obstruction/tfq_0612_po000_jordan_lie_algebra_and_trace_geometry.md) |
| TFQ-0689 | DERIVED | Succession | Wdp Core Finite Carrier Swap And Summation Primitives | [Core](../lean4/WitnessedDifference/Core.lean) | [receipt](../docs/wdp_core_verification.json) | [paper](../dag/derivations/06_wdp/tfq_0689_wdp_core_finite_carrier_swap_and_summation_primitives.md) |
| OWE-01 | OWED | Floor | Constructive Type-Theoretic Host Substrate (S0) |  |  |  |
| OWE-02 | OWED | Floor | Inhabited Off-Diagonal Mark Witness (S1) | [TorsorAndOperations](../lean4/TorsorAndOperations.lean) | [receipt](../docs/torsor_and_operations_verification.json) |  |
| OWE-03 | OWED | Distinction | Symmetry Extension, Composition Law, Retention Axis, and Cost Target Admissions (S2-S5) |  |  |  |
| OWE-04 | OWED | Succession | Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3) |  |  |  |
| OWE-05 | OWED | Floor | Pre-Genesis Diamond-to-Root Bridge Obligation |  |  |  |
| OWE-07 | OWED | Succession | Operational Internal Witness Acquisition and Endogenous Rule Invocation (N21) |  |  |  |
| OWE-10 | OWED | Presentation | Profile Preorder, Unconditional Closure, and Continuum Completeness Bridge (N23, N25, N26) |  |  |  |
| OWE-28 | OWED | Identity of presentations | Holonomy Criterion for Natural Sections Without the Constant-Roots Hypothesis (Choice-Priced) |  |  |  |
| OWE-41 | OWED | Succession | Attainment of the unobstructed change-count bound for every loop-free well-formed target |  |  |  |
| OWE-44 | OWED | Distinction | The four implications into the located reading Bl of the nine readings, in core logic |  |  |  |
| OWE-45 | OWED | Distinction | Converse of the above-point identification for Horn clause sets without decidable equality |  |  |  |
| OWE-59 | OWED | Information | Shannon entropy and the coding theorems need a real-number host |  |  |  |
| OWE-117 | OWED | Roads tried and not needed | The External Witness (SelD) as an Admission of the Side Branch Only, and the Open Question It Raises: Whether Witness Depends on Contrast or Only Its Articulation Does |  |  |  |
| OWE-118 | OWED | Succession | Amplitude addition for finite path sums over a supplied carrier |  |  |  |
| OWE-200 | OWED | Distinction | Host status of the pricing principles: whether excluded middle, Boolean comprehension, unique choice and unique choice into Bool are provable, refutable or independent in Lean core without choice |  |  |  |
| OWE-201 | OWED | Floor | Two-ness outside the three comparison classes of DER-401: a host-wide statement that no construction from a one-point supply yields two distinct points |  |  |  |
| OWE-202 | OWED | Floor | Pointing extraction for an unordered single pair: the price of producing the two ends of a symmetric single-edge relation as data |  |  |  |
| OWE-250 | OWED | Succession | Naturals Recovered without the Host's Nat as Iteration Index or the Host's List as Histories |  |  |  |
| OWE-251 | OWED | Succession | Recursion and the Sum on an Abstract Succession Structure as Functions rather than Relations |  |  |  |
| OWE-350 | OWED | Identity of presentations | Untruncated Univalence for Finite Presentations in a Host with Univalent Identity Types, and Whether It Arises from the Codex Itself |  |  |  |
| IMG-04 | IMAGINED | Physics and quantum comparisons | Finite Quantum Mechanics: Born Rule, Finite Gleason Frame, and CPTP Channels |  |  |  |
| IMG-10 | IMAGINED | Own language | Self-Hosting Cosmos Internal Mathematics, Proof Checker, and Reflective Closure |  |  |  |

```
