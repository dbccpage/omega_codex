# Final agent 3 grade-one worksheet results

The [worksheet index](../../../../lean4/DerivationSources/Integration/Agent3GradeOneFixtures/WORKSHEET.tsv) links all 333 assigned IDs to their result owner, declarations and receipt. The first two packets discharged 270 obligations. This packet discharges 46 more and registers the remaining 17 on the original program's classical Lean terms. The resulting worksheet totals are **316 native discharges and 17 original-host registrations**. The exact statements and dependency lists are available in the linked receipts. The base revision is `b58b68d84412b8ac1df88917c74d6bf3f1db397c`. [First packet](../agent3_grade_one/RESULTS.md) · [Second packet](../agent3_grade_one_completion/RESULTS.md)

The DAG keeps the original-host obligations open for native derivation. Each original-host owner records its Rust replay entry point and the source-bound receipt produced by the Lean kernel. The fifteen rational-gate results refer to the recovered rational operators, which themselves depend on classical choice. The other two use classical reasoning on arbitrary predicates in the recovered topology. Restricting these statements to decidable predicates or changing their arithmetic representation would change the terms.

The source for OWE-4598, OWE-4600 and OWE-4602 contains different statements from parts of their intake descriptions. Each owner distinguishes the precise numbered benchmark from the supplementary results. For OWE-4842 the weighted triangle uses half-units, so the minimum numerator of one gives distance 1/2. For OWE-4789 the CAR current changes the Fock state at each legal hop, making the odd trace zero. Distinct output states leave a sum of squared amplitudes for the second moment. For OWE-4846, listing the images of the labelled inputs in order chooses distinct outputs without replacement. The recovery value at each selected output is forced. At each unused output the recovery may choose one of the input labels or refusal. This gives a bijection with the two lists enumerated by `liftWords`, including empty sets and the case with more inputs than outputs.

## Budget Gate

[Source-bound Lean receipt](BudgetGate.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4436 | DER-24436 | Six pre-genesis operations: only admit changes the admitted count; budget-gated admission of an irreflexive pair iff x != y and used < cap (pg_six_operations_and_primdiff_admission_gate; Section 15) | [`operations_and_pair_budget`](../../../../fm/lean/Derivations/Reasoning/GradeOne/BudgetGate.lean#L11) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/Anomalon/Lean4/QuantumMechanics/DerivationDagQMClosure.lean) |

## Circuit Census

[Source-bound Lean receipt](CircuitCensus.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4254 | DER-24254 | Three concrete wiring mutations have finite counterexamples and fail the generated Lean netlist equality | [`three_wiring_mutations`](../../../../lean4/Reasoning/GradeOne/CircuitCensus.lean#L20) | [source](../omega_products_2026-11-13/s4/RESULTS.md) |
| OWE-4260 | DER-24260 | Circuit receipt: seven authored statements unchanged (5 axiom-free, 1 propext, 1 propext+Quot.sound) plus generated TSV equality | [`checked_circuit_dependencies`](../../../../lean4/Reasoning/GradeOne/CircuitCensus.lean#L41) | [source](../omega_products_2026-11-13/s4/review/REVIEW.md) |

## Constructive Topology

[Source-bound Lean receipt](ConstructiveTopology.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4598 | DER-24598 | All sixteen numbered source benchmarks replay. On the recovered topology, additional declarations establish openness of continuous inverse images of relative opens and product rectangles, and compactness of a singleton | [`continuous_constant`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L114), [`benchmark_24_39`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L129), [`relative_open_preimage`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L168), [`product_rectangle_preimage`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L175), [`compact_singleton`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L183) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/Publication/AuthorReview20261023/N004/Lean4/Topology50.lean) |
| OWE-4600 | DER-24600 | The three numbered declarations establish the identity and composition rules for preimages and Hausdorff separation. An additional finite-subcover proof shows every compact subset of a Hausdorff space is closed | [`benchmark_41_43`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L8), [`separate_finite`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L39), [`compact_hausdorff_closed`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L55) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/Publication/AuthorReview20261023/N004/Lean4/Topology50.lean) |
| OWE-4602 | DER-24602 | The six numbered source declarations establish closure, interior, frontier and preimage properties. Additional declarations establish that finite unions of compact sets are compact and continuous surjective images of connected spaces are connected | [`benchmark_45_50`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L17), [`compact_finite_union`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L85), [`connected_surjective_image`](../../../../fm/lean/Derivations/Reasoning/GradeOne/ConstructiveTopology.lean#L97) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/Publication/AuthorReview20261023/N004/Lean4/Topology50.lean) |

## Finite Algebra

[Source-bound Lean receipt](FiniteAlgebra.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4707 | DER-24707 | For any state rho and any element a of the algebra, tr(a sum_s P_s rho P_s)=tr(a rho) when P_s are central projections (superselection_rule_holds is identically true) | [`pinched_trace`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteAlgebra.lean#L8) | [source](../rust_source_review_2026-11-12/pass2/slice_04_anom_quantum_physics_part_13.md) |
| OWE-4795 | DER-24795 | Stabilizer XX,ZZ,YY: ground energy 1, degeneracy 3; YY=-XX*ZZ | [`pauli_ground`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteAlgebra.lean#L65) | [source](../rust_source_review_2026-11-12/slice_02_anom_tests_b.md) |
| OWE-4838 | DER-24838 | Leibniz rule for matrix 2-jets: (AB)'' = A''B + 2A'B' + AB'' | [`second_order_product`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteAlgebra.lean#L45) | [source](../rust_source_review_2026-11-12/slice_09_qm_homology_linalg.md) |

## Finite Controls

[Source-bound Lean receipt](FiniteControls.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4709 | DER-24709 | For integer numerators of a rational Hermitian 2×2 matrix, clearing the common positive denominator reduces the half trace norm to √D/2 for D ≥ t² and \|t\|/2 otherwise. The Lean calculation sums the signed surd coefficients of the eigenvalue numerators | [`trace_norm_branches`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L13) | [source](../rust_source_review_2026-11-12/pass2/slice_04_anom_quantum_physics_part_13.md) |
| OWE-4714 | DER-24714 | Quadratic-encoding negative control (125 triples in [-2,2]^3, 225 tasks): edge-difference report alone cannot decide correctness ((0,0,0) and (1,1,1) share edges), nor closure alone; cochain route gives no checker-call advantage over direct reconstruction | [`reconstruction_cost`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L46) | [source](../rust_source_review_2026-11-12/pass2/slice_05_anom_wdp_p09.md) |
| OWE-4730 | DER-24730 | The two-element commutative idempotent monoid with identity dagger has a noninvertible element. C₃ has identities and inverses and is associative. For arrows chosen from a root, isotropy coordinates and reconstruction are mutual inverses | [`rooted_coordinates`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L58), [`two_monoids`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L65) | [source](../rust_source_review_2026-11-12/pass2/slice_08_categories_hott_operads_chunk_g3_top_a_2.md) |
| OWE-4830 | DER-24830 | Critical pairs of the system {ab->c, bc->a} are exactly one: abc -> (cc, aa) | [`critical_overlap`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L81) | [source](../rust_source_review_2026-11-12/slice_07_symbol_game_woland.md) |
| OWE-4846 | DER-24846 | The recovery law forces the lift to be injective. For labelled sets of sizes a and b the number of pairs is falling(b,a)·(a+1)^(b−a), using truncated natural subtraction and falling(b,a)=0 when a>b | [`lift_injective`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L85), [`uniform_length`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L105), [`free_count`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L112), [`lift_count`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L120), [`recovery_count`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteControls.lean#L137) | [source](../rust_source_review_2026-11-12/slice_11_probability_state_numbers.md) |

## Finite Graphs

[Source-bound Lean receipt](FiniteGraphs.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4700 | DER-24700 | Z/3 labellings of the 5-edge diamond: 243 labellings in 9 gauge classes of 27 (3^b1 classes of size 3^(V-1)) | [`diamond_gauge_classes`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L103) | [source](../rust_source_review_2026-11-12/pass2/slice_04_anom_quantum_physics_part_11.md) |
| OWE-4769 | DER-24769 | Diamond graph has 8 spanning trees | [`diamond_trees`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L26) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_14.md) |
| OWE-4796 | DER-24796 | Spanning tree counts 8 and 75 | [`two_tree_counts`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L31) | [source](../rust_source_review_2026-11-12/slice_02_anom_tests_b.md) |
| OWE-4828 | DER-24828 | Odd 3-cycle satisfies at most 2 of its 3 parity constraints | [`odd_cycle`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L37) | [source](../rust_source_review_2026-11-12/slice_07_symbol_game_woland.md) |
| OWE-4837 | DER-24837 | All 64 graphs on four vertices have dim H^1 = E - V + components, checked against an independent label-merging oracle | [`graph_cohomology_census`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L78) | [source](../rust_source_review_2026-11-12/slice_09_qm_homology_linalg.md) |
| OWE-4839 | DER-24839 | Independence number of the 5-cycle is 2 (brute force over 32 masks); fractional 5/2 is a literal | [`fractional_five_cycle`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L53), [`five_cycle`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L60) | [source](../rust_source_review_2026-11-12/slice_09_qm_homology_linalg.md) |
| OWE-4842 | DER-24842 | Spanning-forest enumeration of graph L1 repair: two triangles sharing an edge give 4 with 8 forests; three-triangle ring gives 9 with 54 forests; weighted rational triangle 1/2 | [`forest_repair`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L135) | [source](../rust_source_review_2026-11-12/slice_10_contracts_types_solvers.md) |
| OWE-4843 | DER-24843 | Exactly-one/not-both DPLL: the odd cycle of three exactly-one pairs is UNSAT with all three in the deletion-minimal core and each two-subset SAT | [`odd_exact_one`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteGraphs.lean#L43) | [source](../rust_source_review_2026-11-12/slice_10_contracts_types_solvers.md) |

## Finite Readouts

[Source-bound Lean receipt](FiniteReadouts.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4687 | DER-24687 | L=4 M=1 checkerboard: cluster-flip signs (+,-,-,+) give a signed measure; both clusters merons so reduced weight 0 | [`two_merons`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L110) | [source](../rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g7.md) |
| OWE-4689 | DER-24689 | Cayley hyperdeterminant three-tangle: GHZ 1, W 0 | [`three_tangle`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L18) | [source](../rust_source_review_2026-11-12/pass2/slice_04_anom_quantum_physics_part_03.md) |
| OWE-4704 | DER-24704 | Phase damping with Pythagorean Kraus entries multiplies coherence by (p/q)^n exactly; three applications with (3,4,5) give 27/125 | [`kraus_entry`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L28), [`coherence_power`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L44) | [source](../rust_source_review_2026-11-12/pass2/slice_04_anom_quantum_physics_part_12.md) |
| OWE-4708 | DER-24708 | Threshold bound C(p/p_th)^ceil(d/2): least odd d with bound below tau is d=7 for C=1, ratio 1/10, tau=1/1000 | [`first_odd_threshold`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L54) | [source](../rust_source_review_2026-11-12/pass2/slice_04_anom_quantum_physics_part_13.md) |
| OWE-4777 | DER-24777 | observer_functor: tag_reveal is not a group action (counterexample) | [`wrapped_context`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L58) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_18.md) |
| OWE-4780 | DER-24780 | Half-angle tower level 2 has norm 1/20 | [`conjugate_product`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L63) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_19.md) |
| OWE-4789 | DER-24789 | Fermion signs (+,-,-,+); CAR ring traces 1/4, 0, 1/2 | [`atomic_moments`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L134) | [source](../rust_source_review_2026-11-12/slice_02_anom_tests_b.md) |
| OWE-4790 | DER-24790 | Cumulants kappa2=1/4, kappa4=-1/32 | [`centered_cumulants`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L74) | [source](../rust_source_review_2026-11-12/slice_02_anom_tests_b.md) |
| OWE-4793 | DER-24793 | lambda1 closed form gives -1/87426958080 at r=1/192 and -1/706440 at r=1/10 | [`two_coefficients`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L83) | [source](../rust_source_review_2026-11-12/slice_02_anom_tests_b.md) |
| OWE-4797 | DER-24797 | lambda1(r)=-r^4/(4(r+2)(r^2+4r+8)) = -1/87426958080 at r=1/192; 1-(3/4)^4=175/256 | [`coefficient_and_complement`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L86) | [source](../rust_source_review_2026-11-12/slice_03_tfqm_wdp.md) |
| OWE-4813 | DER-24813 | Interfering quadratic readout N(z1+z2) for amplitude pairs (Rust) versus non-interfering sum \|z_i\|^2 (Python) - Rust is fuller statement | [`interfering_readout`](../../../../fm/lean/Math/Reasoning/GradeOne/FiniteReadouts.lean#L92) | [source](../rust_source_review_2026-11-12/slice_05_anom_wdp.md) |

## Frame Integrity

[Source-bound Lean receipt](FrameIntegrity.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4253 | DER-24253 | Framing checks reject all 1,024 single-bit corruptions of a 128-byte frame and handle all 127 fragmentation split positions | [`lost_bit`](../../../../fm/lean/Math/Reasoning/GradeOne/FrameIntegrity.lean#L8), [`injective_step`](../../../../fm/lean/Math/Reasoning/GradeOne/FrameIntegrity.lean#L13), [`injective_steps`](../../../../fm/lean/Math/Reasoning/GradeOne/FrameIntegrity.lean#L24), [`injective_suffix`](../../../../fm/lean/Math/Reasoning/GradeOne/FrameIntegrity.lean#L31), [`frame_integrity`](../../../../fm/lean/Math/Reasoning/GradeOne/FrameIntegrity.lean#L38) | [source](../omega_products_2026-11-13/s4/RESULTS.md) |

## Original Rational Gates

[Source-bound Lean receipt](OriginalRationalGates.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4640 | DER-24640 | Guardrail rejection takes precedence over primary score | [`guardrail_rejects_before_primary`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L7) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N013OperatorLiftsTraceMetricsAndRepresentationLimits/Lean4/Lifts.lean) |
| OWE-4643 | DER-24643 | Primary decrease is accepted | [`primary_decrease_accepts`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L10) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N013OperatorLiftsTraceMetricsAndRepresentationLimits/Lean4/Lifts.lean) |
| OWE-4644 | DER-24644 | Primary increase is rejected | [`primary_increase_rejects`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L13) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N013OperatorLiftsTraceMetricsAndRepresentationLimits/Lean4/Lifts.lean) |
| OWE-4645 | DER-24645 | Secondary increase is rejected | [`secondary_increase_rejects`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L16) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N013OperatorLiftsTraceMetricsAndRepresentationLimits/Lean4/Lifts.lean) |
| OWE-4649 | DER-24649 | Collapsed pair passes | [`collapsed_pair_passes`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L19) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4650 | DER-24650 | Deletion-shaped step passes | [`deletion_shaped_passes`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L22) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4653 | DER-24653 | Lift accepted with licence | [`lift_accepts`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L25) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4654 | DER-24654 | Lift rejected without licence | [`lift_rejects`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L28) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4655 | DER-24655 | Lower xi wins a score tie | [`lower_xi_in_score_tie`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L31) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4657 | DER-24657 | Name orders an exact tie | [`name_orders_exact_tie`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L34) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4658 | DER-24658 | Candidate outside eps loses | [`outside_eps_loses`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L37) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4659 | DER-24659 | Infinite ratio rejects | [`ratio_infinite_rejects`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L40) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4660 | DER-24660 | Positive ratio within threshold admits | [`ratio_positive_admits`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L43) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4661 | DER-24661 | Positive ratio above threshold rejects | [`ratio_positive_rejects`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L46) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |
| OWE-4662 | DER-24662 | Tearing classified after descent | [`tearing_after_descent`](../../../../lean4/Reasoning/GradeOne/OriginalRationalGates.lean#L49) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/PapersLeanRecovery/N018ConstraintLevelRegulationViaMultiChannelObstructionDiagnostics/Lean4/Regulate.lean) |

## Original Topology

[Source-bound Lean receipt](OriginalTopology.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4595 | DER-24595 | All ten numbered source benchmarks replay. The complementary set-algebra checks establish double complement and both De Morgan laws on arbitrary predicates in the original classical host | [`benchmark_01_10`](../../../../fm/lean/Derivations/Reasoning/GradeOne/OriginalTopology.lean#L8), [`complement_laws`](../../../../fm/lean/Derivations/Reasoning/GradeOne/OriginalTopology.lean#L36) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/Publication/AuthorReview20261023/N004/Lean4/Topology50.lean) |
| OWE-4601 | DER-24601 | The original connected-clopen theorem replays under its stated topology and original classical host | [`benchmark_44_44`](../../../../fm/lean/Derivations/Reasoning/GradeOne/OriginalTopology.lean#L31) | [source](../../../../lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/ProposalFidelityProtocolPfp/Papers/Publication/AuthorReview20261023/N004/Lean4/Topology50.lean) |

## Product Relations

[Source-bound Lean receipt](ProductRelations.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4246 | DER-24246 | Independent set oracle: all 16 relations on four binary rows and all 256 relation pairs agree for selection, projection, union, join; aggregates on all 16 inputs | [`relation_oracle`](../../../../fm/lean/Math/Reasoning/GradeOne/ProductRelations.lean#L41) | [source](../omega_products_2026-11-13/s2/REPORT.md) |
| OWE-4247 | DER-24247 | 65x65 join stops on candidate 4097 before inserting an excessive row; cumulative rows stop at 16,384 | [`resource_cutoffs`](../../../../fm/lean/Math/Reasoning/GradeOne/ProductRelations.lean#L49) | [source](../omega_products_2026-11-13/s2/REPORT.md) |

## Small Matrix Fixtures

[Source-bound Lean receipt](SmallMatrixFixtures.json)

| Obligation | Owner | Result on the supplied terms | Checked declarations | Provenance |
| --- | --- | --- | --- | --- |
| OWE-4685 | DER-24685 | Signed 2x2 T=[[2,1],[-1,0]] has integer inverse [[0,-1],[1,2]], preserves basis mass but is not stochastic (legacy stochastic_package.rs) | [`signed_inverse`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L14) | [source](../rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g4.md) |
| OWE-4686 | DER-24686 | Census of 81 integer 2x2 matrices over {-1,0,1}: 100 admitted (matrix,partition) pairs, 62 refused; constant block sums need not imply equal rows with signed entries | [`two_partitions`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L28) | [source](../rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g7.md) |
| OWE-4742 | DER-24742 | Exact structure-constant bracket admitted only after antisymmetry and Jacobi are verified in BigRational (so(3) accepted, non-Jacobi tables refused) | [`structure_constants`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L93) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_04.md) |
| OWE-4746 | DER-24746 | Commutant dimension by solving XG - GX = 0: diag(0,1,2) gives 3, diag(0,0,1) gives 5, empty list gives 9 | [`diagonal_constraints`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L39) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_06.md) |
| OWE-4754 | DER-24754 | Boolean 2x2 swap matrix has no Boolean square root | [`swap_has_no_root`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L53) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_09.md) |
| OWE-4756 | DER-24756 | Commutant dimension: diag(0,1,2) has commutant dim 3, diag(0,0,1) has dim 5 | [`diagonal_blocks`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L46) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_10.md) |
| OWE-4759 | DER-24759 | Linear elimination returns a left-null vector y (y*A=0, y*b!=0) as no-solution certificate | [`inconsistent_left_witness`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L58) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_11.md) |
| OWE-4765 | DER-24765 | Smith normal form checked on all 729 2x3 matrices with entries in {-1,0,1}, det U=±1, det V=±1 | [`smith_grid`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L156) | [source](../rust_source_review_2026-11-12/pass2/slice_09_qm_homology_linalg_remaining_13.md) |
| OWE-4804 | DER-24804 | Transpose map is not CP: exact Choi PSD test refuses it with a replayed negative vector | [`transpose_choi_negative`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L65) | [source](../rust_source_review_2026-11-12/slice_04_anom_quantum_physics.md) |
| OWE-4836 | DER-24836 | A rank count rank d0 + rank d1 = dim C^1 does not replace d1 d0 = 0 (countermodel) | [`rank_without_complex`](../../../../lean4/Reasoning/GradeOne/SmallMatrixFixtures.lean#L72) | [source](../rust_source_review_2026-11-12/slice_09_qm_homology_linalg.md) |

## Adversarial checks

The final packet contains 65 native Lean declarations across ten modules. Fourteen exact Rust cases ran through the fixture checker. The circuit replay compares all three newly translated TSV variants against their Lean functions for every input. During review, Lean rejected deletion of a Smith column operation, a current hop that keeps the starting state, and a change to the weighted triangle. The original-host replay rejected substitution of the primary-increase theorem for the primary-decrease worksheet entry.

## Replay

From the repository root, use the pinned Lean toolchain on `PATH`. The first command checks one native module. The second builds and compares both original-host receipts. The third runs the named Rust tests against the original implementations and checks that each exact test ran and passed.

```sh
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.GradeOne.FiniteControls --verify-receipt
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_grade_one_original_hosts
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_grade_one_finite_fixtures
```
