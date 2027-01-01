# Local Green, Global Red claim ledger

Use a volume and claim ID together when citing a row. Each chapter retains its original identifiers, evidence categories, and verification qualifications. See the [monograph](paper.md), the [change log](paper_change_log.md), and the [corpus guide](lean4/README.md).

### Contents

1. [Volume I — Evaluated Path Kernels for Composed Agent Reliability](#volume-i)
2. [Volume II — Organizational Evaluator Gluing](#volume-ii)
3. [Volume III — A Finite Evaluator Overlay Across Six System Roles](#volume-iii)
4. [Volume IV — Finite-Stage Solvability and Completion-Relative Obstruction](#volume-iv)
5. [Volume V — Detection and Recovery in Finite Linear Evaluation Models](#volume-v)
6. [Volume VI — Blind Spots Under Nonlinear Aggregation and Adjoint Probing](#volume-vi)
7. [Volume VII — Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition](#volume-vii)
8. [Volume VIII — Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing](#volume-viii)
9. [Volume IX — Distinction, Composition, and the Cost of Repair](#volume-ix)

<a name="volume-i"></a>

## Volume I — Evaluated Path Kernels for Composed Agent Reliability

**Paper:** Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability

**Version:** 1.2.5

**Republication date:** 2026-10-15

This ledger records the strongest supported reading of each substantive
claim. The canonical manuscript is [Volume I](paper.md#volume-i).

### Status vocabulary

- **Definition:** notation or a declared model.
- **Finite theorem:** proved for the stated finite Boolean/integer setting.
- **Conditional theorem:** proved only under the listed hypotheses.
- **Computed fixture:** exact output for explicitly supplied data.
- **Model consequence:** algebra inside an explicitly chosen engineering
  model.
- **Empirical hypothesis:** a falsifiable claim not tested by this package.
- **Positioning:** comparison with prior work; not an equivalence theorem.
- **Scope:** a boundary on interpretation.

Python tests check executable counterparts but are not proofs of claims about
deployed systems. Lean declarations prove only their typed statements.

### Core calculus

| ID | Status | Statement | Evidence and conditions |
|---|---|---|---|
| B1 | Finite theorem by counterexample | Local passes do not imply a global pass. | The tuple \((1,1,0)\) has \(\Delta_E=-1\). Lean root declaration B1_local_green_global_red_witness; Python five-trace tests. |
| B2 | Computed fixture | The five traces have LPR \(3/5\), GPR \(1/5\), mean defect \(-2/5\), and NGD \(2/5\). | Lean declarations B2_phone_identity and B2b–B2e; make_five_trace_phone_test and EPKMetrics.compute. |
| B3 | Scope | Trajectories and weights are finite symbolic records with classical non-negative weights. | Model definition. No wavefunction, complex amplitude, or Born rule is used. |
| B4 | Definition | \(Z_E(b\mid a)=\sum_\gamma E(\gamma)w(\gamma)\). | Manuscript Section 1 and EvaluatedPathKernel. The real exponential instance is prose/Python, not Lean real analysis. |
| C1 | Conditional theorem | Under G1–G3, evaluated path kernels compose over the boundary slice. Type equivalence, faithful enumeration, and factorization of the weighted sum are separate obligations. | Manuscript Theorem 1 and the three-way split in Section 3. Lean C1_kernel_composition_under_G1_G2_G3 and C1b are integer-weight identities. C1c_g1_set_isomorphism is type equivalence from supplied splitting and concatenation data. C1d_raw_kernel_composition_under_G1_G2_G3 factors a sum over a generated list and does not by itself require that list to enumerate an external path set once. Python `test_kernel_composition_theorem_under_g1_g3` and `test_list_sum_can_double_count_one_global_path`. |
| C2 | Definition | G1 is a bijection between global paths and the dependent disjoint union of all compatible segment pairs; G2 is multiplicative weight; G3 is evaluator factorization. G1's faithful enumeration is not implied by C1c or by C1d alone. | Manuscript Section 3; Lean G1_BoundarySliceDecomposition and C1c_g1_set_isomorphism; Python BoundarySlice.validate_unique_decomposition, including the empty-global/nonempty-segments countermodel. The double-count example is two segment pairs whose concatenations are the same recorded path. |
| D1 | Definition plus finite range theorem | \(\Delta_E=E_g-E_1E_2\in\{-1,0,1\}\). | Lean D1_delta_trichotomy; calculate_evaluator_defect. |
| D2 | Conditional theorem | Under G1 and G2, \(Z_E=\sum ZZ+R_E\). | Manuscript Section 4; Lean `D2_defect_corrected_kernel_identity` gives additivity. `PaperAE004.corrected_matrix_kernel` supplies the matrix term for listed Cartesian rows with factored integer weights. Python action residual tests. |
| D3 | Conditional theorem | With weight defect \(\Delta_w\), the contribution has the four-term expansion in Section 4. | Lean D3_fully_corrected_kernel_identity checks the abstract integer expansion. The displayed real exponential specialization is outside this integer theorem. Python `test_four_term_contribution_expansion`. |
| D4 | Finite theorem | Zero signed residual does not imply pointwise zero defect. | One NGD and one PGD cancel. Lean D4_cancellation_not_pointwise_zero; Python cancellation mutation. |

### Finite diagnostic identities

For this table, all claims concern a finite list of binary verdict triples.
Count identities become rate identities after division by a nonzero sample
size.

| ID | Status | Statement | Lean root declaration |
|---|---|---|---|
| E1 | Definition | LPR, GPR, NGD, PGD, ZDR, EGD, RKE, and nRKE are the statistics defined in Section 2 and the code. | E1_ngd_pgd_zdr_partition formally verifies the class partition. |
| E2 | Finite theorem | Global-pass count minus local-pass count equals the signed defect sum. | E2_count_gap_eq_delta_sum. Python `test_e2_count_gap_equals_signed_defect_sum` calls `EPKMetrics.verify_identities`. |
| E3 | Finite theorem | Local-pass count does not determine global passes, NGD, or signed defect. | E3_local_pass_count_does_not_determine_global. Python `test_e3_same_local_count_different_global`. |
| E4 | Finite theorem | The local-only quotient cannot carry \(E_g\) or \(\Delta_E\). | E4_local_dashboard_does_not_carry_global_or_delta. Python `test_e4_same_local_product_different_global`. |
| E5 | Finite theorem | NGD, PGD, and ZDR have the Boolean normal forms shown in Section 2. | E5_defect_class_semantic_normal_forms. Python `test_e5_defect_kind_matches_boolean_classes`. |
| E6 | Finite theorem | EGD count is zero iff every trace is ZDR. | E6_egd_zero_iff_all_zdr. Python `test_e6_egd_zero_iff_all_zdr`. |
| E7 | Finite theorem | EGD count equals NGD plus PGD and complements ZDR. | E7_egd_decomposition. Python `EPKMetrics.verify_identities`. |
| E8 | Finite theorem | Signed defect equals PGD count minus NGD count. | E8_signed_defect_balance. Python `EPKMetrics.verify_identities`. |
| E9 | Finite theorem | LPR and GPR do not determine EGD or the defect partition. With only \(N\), \(l\), and \(g\) retained, \(\max(0,l-g)\le n_-\le\min(l,N-g)\) and \(\lvert l-g\rvert\le n_-+n_+\le\min(l+g,2N-l-g)\). Both endpoint pairs are attained. | E9_pass_rates_do_not_determine_egd. E11_ngd_bounded_by_local_pass_count is the coarser bound \(n_-\le l\) only. No `LggrIDecomposition` or `LggrISignedBalance` is in this package. In `lean4/LGGR/Contingency.lean`, `sharp_defect_endpoints` attains both bounds and `egd_parity` excludes counts of the wrong parity. Python `defect_bounds`; `defect_bounds(100, 80, 80)` is NGD `(0, 20)` and EGD `(0, 40)`. |
| E10 | Finite theorem | EGD and signed defect reconstruct NGD and PGD counts. | E10_defect_moment_reconstruction. Python `EPKMetrics.verify_identities`. |
| E11 | Finite theorem | NGD count is bounded by local-pass count. | E11_ngd_bounded_by_local_pass_count. Python `test_e11_ngd_count_is_bounded_by_local_passes`. |
| E12 | Finite theorem | The diagnostic pair \((L,E_g)\) carries the defect packet. | E12_diagnostic_dashboard_factors. Python `test_e12_same_dashboard_same_defect`. |
| E13 | Finite theorem | The defect packet alone does not determine either absolute verdict. The loss is at zero defect: \((L,E_G)\mapsto\Delta_E\) identifies joint acceptance with joint rejection. A nonzero defect does determine both absolute verdicts. | E13_defect_packet_non_sufficiency. Python `test_e13_same_defect_different_verdicts` and `test_diagnostic_quotient_loses_information_only_at_zero_defect`. |
| E14 | Finite theorem | The packet plus either absolute verdict determines the other. | E14_defect_packet_plus_local_determines_global and source-file dual theorem. Python `test_e14_defect_plus_local_determines_global`. |
| E15 | Finite theorem | Defect-packet equality is equivalent to defect-kind equality. | E15_defect_packet_eq_iff_defect_kind_eq. Python `test_e15_defect_kind_agrees_with_defect_value`. |
| E16 | Finite theorem | No Boolean key exactly represents the four-class diagnostic quotient. The defect packet has three classes. | `every_diagnostic_pair`, `every_defect_kind` and `E16_bool_dashboard_cannot_be_exact`. Python `test_e16_one_boolean_key_collides`. |
| E17 | Finite theorem | A carrier collision is a zero-relation in the induced carrier quotient. | E17_carrier_collision_induces_zero_relation. Python `test_e17_carrier_collision_agrees` calls `carrier_verdicts_agree`. |
| E18 | Finite theorem | Global failures partition into NGD and local-red/global-red cases. | E18_global_failure_decomposition. Python `test_e18_h2_failure_partition` calls `EPKMetrics.failure_partition_holds`. |

### Conditional engineering models

| ID | Status | Statement | Evidence and limit |
|---|---|---|---|
| F1 | Empirical hypothesis | Pre-terminal historical defect features may improve held-out global-failure prediction over local-pass features alone. | Section 9 protocol. No benchmark run is included. Same-trace NGD is excluded as a predictor because it contains the terminal verdict. |
| F2 | Model consequence | If \(C,D\) are differentiable, \(S=C(1-D)\) has derivative \(S'=C'(1-D)-CD'\); an interior optimum satisfies \(C'(1-D)=CD'\). | Ordinary product rule in prose. Lean activation_derivative_formula checks an integer algebraic shadow, not differentiation over the reals. Python `test_activation_density_first_order_condition`. |
| F3 | Conditional theorem | A strict positive-to-negative single crossing of \(S'\) yields the stated reversal around the crossing. | Assumes the sign pattern. Lean SingleCrossing declarations check the implication in an integer model. The paper does not derive the sign pattern. Python `test_activation_density_curve`. |
| F4 | Computed fixture | On a nonempty finite candidate set, Product-of-Experts energies add under the declared Gibbs/product form. Normalization requires a strictly positive denominator, equivalently a candidate in every expert's positive support. Under that condition, a zero hard factor forces that candidate's normalized probability to zero. | Checked on the declared finite instances by Python ReliabilityModels.normalized_product_of_experts, including the disjoint-support refusal test. Not a Lean theorem. |
| F5 | Positioning | Product and mixture aggregation expose different false-accept/false-reject pressures. | Engineering interpretation, not a dominance theorem; Jacobs et al. (1991) and Hinton (2002). |

### Experiment and implementation

| ID | Status | Statement | Evidence and limit |
|---|---|---|---|
| P1 | Empirical program | Multi-step agent benchmarks can be instrumented with a declared local/global evaluator split. | Section 9. The cited benchmarks do not supply that split automatically. The P prefix avoids collision with structural hypotheses G1–G4. |
| P2 | Computed fixture | Synthetic tables and plots satisfy the finite identities. | generate_figures.py and Python tests. Not sampled deployment data. |
| P3 | Implementation fact | The reference engine implements states, paths, boundaries, defects, metrics, weights, and observed degeneracy warnings. | code/python/epk_core.py and code/python/tests. |
| P4 | Scope | Design implications and falsification criteria do not establish deployment reliability. | Sections 5, 9, and 10. |
| P5 | Conditional theorem | Proposal-weighted kernels compose under G1–G4. Recorded proposal mass may be zero. Zero mass is not the absence of an admitted path. | Lean P5_proposal_weighted_composition_under_G1_G2_G3_G4; Python proposal/hybrid tests, including a segment with `proposal_prob=0.0`. |
| P6 | Positioning | Cellular-sheaf gluing is adjacent language, not an identification with this defect. | Hansen and Ghrist (2019). No sheaf or cohomology class is constructed here. |

### Evaluator adequacy and modeling boundary

| ID | Status | Statement | Evidence and limit |
|---|---|---|---|
| H1 | Finite counterexamples | Constant or tautological evaluator configurations can force an uninformative zero defect. An individually constant local evaluator is flagged, including one constantly accepting evaluator paired with a varying evaluator. | DetectorAdequacyGuard warnings, including CONSTANT_LOCAL_EVALUATOR, and finite Lean examples. Python `test_r5_guard_detects_constant_degeneracies` and `test_constant_accepting_local_evaluator_is_flagged`. A warning is not a certificate of adequacy. |
| H2a | Conditional finite theorem | Under the declared structural detector guard, NGD count is strictly below global-failure count. | Lean H2_structural_guard_implies_ngd_strictly_below_global_failure. `ngd_strict_gap_iff_joint_rejection` shows the gap requires exactly a joint rejection, which the guard supplies directly. Python `ngd_below_failure_given_both_witnesses` checks the count gap once both witnesses are present. |
| H2b | Finite theorem | Global failures partition into NGD and local-red/global-red cases. | Lean H2b_one_minus_gpr_eq_ngd_add_lrgr and E18_global_failure_decomposition. Python `failure_partition_holds`. |
| H2c | Finite model consequence | If every local product equals one, LRGR and PGD counts vanish. NGD and EGD counts both equal global failures. The rate statement requires a nonempty sample. | Lean `PaperAE004.always_local_pass_counts`. Python test_vacuous_local_accepts_collapse_defect_counts. This is not an adequacy certificate. |
| H3 | Scope | This package is a research artifact, not operational authorization. | Publication status; not a mathematical theorem. |
| H4 | Scope | Sample proportions and proposal weights have classical finite semantics. | Sections 1 and 6. |
| H5 | Definition | The model begins with declared finite recorded states and paths. | State and TrajectorySegment; no continuous latent state space is inferred. |
| H6 | Positioning | The residual is a finite gluing mismatch, not a cohomology class. | No cochain complex or topological invariant occurs in the construction. |
| H7 | Mechanization status | Lean covers the finite Boolean and integer-weight claims named in docs/lean_claim_map.md. | A current build and axiom report are release checks. Real exponential weights and differentiable activation are outside Lean scope. |

### Carrier quotient

Let \(\pi:\Omega\to P\) be a finite observation carrier and let
\(\Pi\) be the product carrier for a composed pair.

| ID | Status | Statement | Evidence and conditions |
|---|---|---|---|
| I1 | Conditional finite theorem | A target verdict that varies within a \(\pi\)-fiber cannot factor through \(\pi\). | Lean I1_verdict_ceiling. Python `verdict_ceiling_witness` on the collapsing carrier. |
| I2 | Conditional finite theorem | Two realized traces in the same carrier fiber are indistinguishable to every carrier-bounded evaluator. | Lean `PaperAE004.witness_fabrication_indistinguishable` in `lean4/LGGR/EvaluatedPathKernels.lean`. Python `carrier_verdicts_agree`. The names “witness” and “fabrication” denote supplied predicates, not an automatic semantic classifier. |
| I3 | Finite theorem | If \(E_1=e_1\circ\pi_1\) and \(E_2=e_2\circ\pi_2\), the local product is invariant on joint-carrier fibers. An evaluator that reads outside its declared packet need not be invariant on that packet's fibers. | Lean I3_local_product_invariant, which assumes the factorization by construction and was not modified. Python `composed_local_product` on the demo pair, and the negative control `outside_packet_product`. |
| I4 | Conditional finite theorem | A locally green fiber with mixed global verdicts contains an NGD trace. | Lean I4_green_mixed_forces_negative_defect. Python `negative_defect_trace`. |
| I5 | Conditional finite theorem | For a locally green mixed pair, global-pass count is strictly below local-pass count. | Lean I5_green_mixed_strict_pass_gap. Python `strict_pass_gap`. |
| I6 | Finite theorem | Post-composition cannot separate two already collided carrier records. | Lean I6_no_downstream_refinement. Python `downstream_verdicts_agree`. |
| I7a | Conditional finite theorem | If \(E_g\) is fiber-invariant, the diagnostic pair \((L,E_g)\) descends to the packet quotient. | Lean I7a_diagnostic_pair_factors_when_Eg_invariant. Python `class_factor` on a constant global verdict. |
| I7b | Conditional finite theorem | If \(E_g\) differs on two members of one packet fiber, \(E_g\) itself cannot factor through the packet quotient. | Lean I7b_Eg_no_factor_through_packet_quotient_of_mixed. Python `class_factor` on the mixed demo. This row does not assert non-factorization of every diagnostic component. |

### Open work

1. Mechanize the displayed real-valued exponential specialization.
2. Mechanize the differentiable activation model rather than its integer
   algebraic shadow.
3. Run the prospective held-out benchmark protocol with independently
   justified, non-constant evaluators.
4. Report uncertainty and evaluator-sensitivity analyses for those empirical
   measurements.

No item in this list is presented as completed by the current package.

<a name="volume-ii"></a>

## Volume II — Organizational Evaluator Gluing

**Version:** 1.3.2

**Date:** 2026-10-15

This ledger separates mathematical statements, definitions, implementation
contracts, and interpretation. The structured `Mechanization` column identifies
which rows have Lean support. A Lean theorem supports only the statement in its
row; it does not mechanize the organizational reading.

| ID | Statement | Type | Mechanization | Lean evidence | Python evidence | Status |
| --- | --- | --- | --- | --- | --- | --- |
| M1 | For Boolean global verdict `E_G` and local product `L`, `Δ_E = E_G - L` lies in `{-1,0,1}`. | theorem | LEAN | `LGGR.orgDelta_range` | `TestEvaluatorGluingDefect.test_defect_trichotomy_and_invariants` | checked |
| M2 | `Δ_E=-1` iff `E_G=false` and `L=true`. | theorem | LEAN | `LGGR.orgDelta_is_negative_one_iff` | `TestOrganizationalEvaluatorSystem.test_system_evaluation_success` | checked |
| M3 | Recovery of `E_G` from the third bit on one record, together with `gAuth=true` and `gTime=true`, does not imply `E_G=E1∧E2`. | finite counterexample | LEAN | `LGGR.weak_boundary_sufficiency_does_not_force_factorization` | `TestWeakSufficiencyAuditor.test_weak_sufficiency_counterexample` | checked |
| M4 | Given weak recovery of `E_G`, product sufficiency is equivalent to evaluator factorization. | theorem | LEAN | `LGGR.product_sufficiency_iff_evaluator_factorization` | `FiniteTheoremCensus.product_sufficiency_iff_factorization_census` | checked |
| M5 | Three legal defect values can have a sum outside `{-1,0,1}`. | finite counterexample | LEAN | `LGGR.three_binary_defects_sum_can_leave_binary_range` | `TestNonAdditivityAuditor.test_direct_scalar_sum_range_violation` | checked |
| M6 | `Δ_E=0` does not imply that both global and local-product verdicts pass. | finite counterexample | LEAN | `LGGR.zero_defect_does_not_imply_all_pass` | `TestDetectorAdequacyGuard.test_audit_verdict_asymmetry_and_diagnostics` | checked |
| M7 | Setting the complete local product equal to the global evaluator forces zero defect on that assignment. The observation does not reveal provenance. If one local validator copies `E_G`, passing peer validators are a sufficient specialization of the product identity; a copied validator plus a failing peer need not agree. Collapse is a separate structural claim. | theorem and finite countermodel | LEAN | `LGGR.aligned_validator_forces_zero_defect`; `LGGR.copied_bit_zero_iff`, `LGGR.copied_bit_failing_peer` | `TestDetectorAdequacyGuard.test_model_a_and_model_b_agree_without_showing_provenance`; `TestDetectorAdequacyGuard.test_copied_global_validator_with_failing_peer_is_not_collapsing` | checked |
| M8 | If the global evaluator differs on two traces in one joint-carrier class, it cannot factor through the carrier quotient. | theorem | LEAN | `LGGR.boundary_carrier_mixing_blocks_quotient_factorization` | `FiniteTheoremCensus.quotient_factor_table` | checked |
| M9 | Under carrier-local evaluators, if two traces have the same joint carrier, their global verdicts differ, and one trace is locally green, then one of the two traces has `Δ_E = -1`. | theorem | LEAN | `LGGR.boundary_carrier_mixing_forces_lggr` | `FiniteTheoremCensus.negative_defect_witness` | checked |
| D1 | Governance readiness is `gRep ∧ gAuth ∧ gTime`; therefore readiness implies `gAuth`. | definition and conjunction elimination | LEAN | `LGGR.governancePrerequisitesSatisfied`; `LGGR.governance_prerequisites_require_auth` | `OrganizationalClosureConditions.governance_prerequisites_satisfied` | implemented and checked |
| D2 | Checked agreement is zero defect together with the supplied governance flags. It permits joint failure. Passing agreement also requires the global verdict. Joint failure with the flags true is agreement without passing agreement. | definition and Boolean equivalences | LEAN | `OrganizationalExample.checkedAgreement_iff` and `OrganizationalExample.passingAgreement_iff` | `OrganizationalClosureConditions.passing_agreement`; compatibility name `is_checked_closure_eligible` | implemented |
| D3 | `gAuth` is true only when the declared owner has authority and accountability. | definition | PYTHON | Boolean field only | `BoundaryOwner.is_complete` | implemented |
| J1 | The action sets `{a,b}`, `{b,c}`, and `{c,a}` are each nonempty, each pair intersects, and the triple intersection is empty. This is an organizational specialization of pairwise-versus-global intersection. It is not the Boolean constraint theorem in the opened `PairwiseGlobalObstruction` file and it is not a new foundation. | finite example | LEAN | `JointRepairExample.eachUnitNonempty`, `eachPairIntersects` and `tripleIntersectionEmpty` | `organizational_joint_repair_example` | implemented |
| I1 | Local evaluators can model unit checks and `E_G` an end-to-end check. | interpretation | PROSE | none | generic and named example constructors | illustrative |
| I2 | A Shapley value can describe contributions for a user-supplied coalitional value function. | implementation contract | PYTHON | none | `TestNonAdditivityAuditor.test_shapley_attribution` | checked in Python |
| R1 | Evaluator callbacks reject every value whose exact Python type is not `bool`, including integer and float stand-ins; valid verdicts produce integer `0/1` records. Inconsistent records, malformed cuts, empty detector samples, and evidence-level escalation attempts are also rejected. | computational robustness contract | PYTHON | none | `test_invasive_injections.py` and constructor tests | checked |
| R2 | The public notebook executes from start to finish without a pre-existing kernel state. | computational reproducibility contract | PYTHON | none | `test_notebook_executes_headlessly` | checked when suite passes |

### Formal scope

The [joint-carrier module](lean4/LGGR/JointCarriers.lean) contains the Volume II declarations. The [corpus audit](lean4/LGGR/Audit.lean) checks their axiom dependencies.
Only the quotient equality lemma and the two quotient factorization results
use `Quot.sound`. The flags in D3 have no organizational interpretation
checked by Lean.

### Interpretation scope

Named scenarios in the Python module are fixed Boolean examples. They do not
establish historical causation, organizational fault, risk estimates, or
predictions. No empirical claim in an earlier draft is load-bearing for M1–M9.

### Release evidence

The release is ready to pin only after all of the following are rerun on the
final bytes:

1. frozen `uv.lock` replay with branch-aware Python coverage at or above 95 percent;
2. headless notebook execution;
3. Lean build, source scan, axiom census, and verification of the declaration references in `docs/lean_claim_map.md`;
4. figure and paper-artifact regeneration;
5. visual PDF inspection; and
6. two-way deposit-manifest verification.

<a name="volume-iii"></a>

## Volume III — A Finite Evaluator Overlay Across Six System Roles

**Paper:** A finite evaluator overlay across six system roles\
**Date:** 2026-10-15 (evidence-capture baseline: 2026-10-15)\
**Version:** 1.5.3\
**Primary manuscript:** paper.md\
**Evidence boundary:** paper-local Python and Lean 4 sources

This ledger records the claims retained by the thin synthesis paper. Earlier
omnibus releases contained many interface-schema claims. Version 1.5.0 removes
those claims from the paper rather than silently treating their Boolean
declaration checks as semantic theorems.

### 1. Claim inventory

| ID | paper location | exact claim | type | evidence |
|---|---|---|---|---|
| LGGR3-C01 | §3.1 | For binary $e_1,e_2,e_g$, define $\Delta_E=e_g-e_1e_2$. | [DEFINITION] | Python EvaluatorVerdictTriple; Lean LGGR3.defect |
| LGGR3-C02 | Proposition 1 | For binary inputs, $\Delta_E\in\{-1,0,1\}$ with the stated sign interpretations. | [PROVEN] | Lean LGGR3.binary_signs and LGGR3.defect_range. LGGR3.unrestricted_defect shows why the binary restriction matters. |
| LGGR3-C03 | Proposition 2 | $(1,1,0)$ is a local-green/global-red witness with defect $-1$. | [PROVEN] | displayed substitution; Python and Lean witnesses |
| LGGR3-C04 | Theorem 1 | On every finite sample, $\sum e_g-\sum e_1e_2=\sum\Delta_E$. | [PROVEN] | finite distributivity; Python audit_sample; Lean LGGR3.global_sub_local_eq_defect_sum |
| LGGR3-C05 | Proposition 3 | Zero aggregate defect need not mean zero pointwise defects. | [PROVEN] | binary triples $(0,1,1)$ and $(1,1,0)$; Lean LGGR3.binary_defect_cancellation; Python AggregateAudit.has_aggregate_cancellation in test_mutation_09_aggregate_cancellation_then_pointwise_recovery |
| LGGR3-C06 | §4.2 | The five archived triples have totals $(G,L,D)=(1,3,-2)$. | [WORKED EXAMPLE] | Python phone_test; Lean LGGR3.phone_totals |
| LGGR3-C07 | Theorem 2 | If the composite integer weights are the flattened products of the boundary weight lists, the composite sum equals the sum over boundaries of left-sum times right-sum, and the residual is zero. | [PROVEN] | Lean LGGR3.factorized_integer_kernel_has_zero_residual; Python integer_kernel_residual_is_zero in test_integer_kernel_reindexes; Python audit_kernel_composition in test_explicit_boundary_bijection_and_unweighted_kernel. Real exponentials remain PL-025-8. |
| LGGR3-C08 | Theorem 3 | A Boolean evaluator has a unique descent to the quotient exactly when it is constant on every class. | [PROVEN] | Lean LGGR3.quotient_descent_iff and LGGR3.quotient_evaluator_constant. Python descend_evaluator on finite records. |
| LGGR3-C09 | Corollary 3.1 | Mixed verdicts obstruct descent of the evaluator. A fixed local product transfers the obstruction to the defect. | [PROVEN] | LGGR3.quotient_evaluator_obstruction and LGGR3.defect_eq_iff_global_eq. LGGR3.mixed_global_with_constant_defect shows what fails without the fixed product. |
| LGGR3-C10 | §7 | Six role labels use a common verdict record with supplied context. | [DEFINITION] | Lean LGGR3.roles_exact checks enumeration only. Python RoleOverlay accepts context labels without proving adequacy. |
| LGGR3-C11 | Proposition 4 | For $S_w(R)=wR$, changing $w$ can change the score of fixed $R$. | [PROVEN] | witness $(R,w,w')=(1,1,2)$; Lean LGGR3.observer_weights_can_change_a_score; Python observer_score in test_observer_score_and_fixed_observation |
| LGGR3-C12 | Propositions 5–6 | Preserving all three verdicts preserves the signed defect. Equal verdict triples need not identify the same observation. | [PROVEN, CONDITIONAL] | LGGR3.fixed_observation_preserves_defect, LGGR3.defect_transport and LGGR3.verdicts_do_not_identify_records. |
| LGGR3-C13 | §8 | The paper uses a signed comparison defect, not a claimed $C^0\to C^1\to C^2$ cochain complex. | [SCOPE FENCE] | ordinary-language scope statement in the manuscript |
| LGGR3-C14 | §10 | Variation in output alone cannot certify accuracy. A task-specific adequacy test remains open. | [COUNTEREXAMPLE / OPEN] | LGGR3.varying_output_can_be_always_wrong, PL-025-6. |
| LGGR3-C15 | §11 | Sheaf, contract, weighted-automata, and monadic formalisms are related languages, not identified theories. | [INTERPRETIVE] | cited primary literature |

### 2. Paper-to-Lean boundary

The [descent and transport module](lean4/LGGR/DescentAndTransport.lean)
defines namespace `LGGR3`. The [corpus guide](lean4/README.md) gives the build
and audit commands.

| claim | exported declaration | status | exact limitation |
|---|---|---|---|
| C01 | LGGR3.defect | MECHANIZED | Lean integer definition only. Python test_all_binary_triples |
| C02 | LGGR3.defect_range | MECHANIZED | assumes each input is 0 or 1. Python test_classify_defect |
| C03 | LGGR3.local_green_global_red | MECHANIZED | finite integer witness only. Python test_all_binary_triples |
| C04 | LGGR3.global_sub_local_eq_defect_sum | MECHANIZED | finite lists of integer triples. Python test_finite_sample_identity_and_empty_sample |
| C05 | LGGR3.binary_defect_cancellation | MECHANIZED | two explicit binary verdict triples with nonzero cancelling defects. Python test_mutation_09_aggregate_cancellation_then_pointwise_recovery |
| C06 | LGGR3.phone_totals | MECHANIZED | fixed five-trace fixture. Python test_phone_test_exact_totals |
| C07 | LGGR3.factorized_integer_kernel_has_zero_residual | MECHANIZED | Lean integer reindexing of factorized weights. Python test_integer_kernel_reindexes. Real exponential kernel remains PL-025-8 |
| C08 | LGGR3.quotient_descent_iff | MECHANIZED | Existence and uniqueness for Boolean evaluators on any setoid. Python test_actual_quotient_classes_construct_descended_evaluator. |
| C09 | LGGR3.quotient_evaluator_obstruction | MECHANIZED | obstruction for any equivalent pair with mixed Boolean verdicts. Python test_actual_mixed_class_blocks_descent |
| C10 | LGGR3.roles_exact | MECHANIZED-PARTIAL | Length, coverage and no duplicate constructors. No interpretation of the labels. |
| C11 | LGGR3.observer_weights_can_change_a_score | MECHANIZED | integer weighted score. Python test_observer_score_and_fixed_observation |
| C12 | LGGR3.defect_transport | MECHANIZED | Assumes all verdicts commute with the supplied map. Python checks equality of individual triples. |
| C14 | LGGR3.varying_output_can_be_always_wrong | COUNTEREXAMPLE / OPEN | No positive task-specific adequacy theorem. |

The byte-order example illustrates transport. LGGR3.transport_exists_iff
characterizes existence on realized reports, and LGGR3.invertible_transport_iff
characterizes invertibility. LGGR3.equal_fibers_do_not_validate_chosen_transport
refutes the stronger claim about a preselected function. LGGR3.direct_pass_iff
and LGGR3.byte_order_counts verify the direct count, while
LGGR3.byte_transport_roundtrip covers all transported inputs.

### 3. Python binding

| claim | production symbol | decisive tests |
|---|---|---|
| C01--C03 | EvaluatorVerdictTriple; classify_defect | test_all_binary_triples; test_invalid_verdicts_are_rejected |
| C04--C06 | audit_sample; phone_test | test_finite_sample_identity_and_empty_sample; test_phone_test_exact_totals; test_mutation_09_aggregate_cancellation_then_pointwise_recovery |
| C07 | integer_kernel_residual_is_zero; compatible_segment_pairs; boundary_bijection_report; audit_kernel_composition | test_integer_kernel_reindexes; test_explicit_boundary_bijection_and_unweighted_kernel; test_proposal_weighted_kernel_uses_computed_g4; mutation tests 02--08 |
| C08--C09 | quotient_class_violations; descend_evaluator | test_actual_quotient_classes_construct_descended_evaluator; test_actual_mixed_class_blocks_descent; mutation test 10 |
| C10 | RoleOverlay; ROLE_NAMES | test_role_overlay_has_exact_six_roles_and_context |
| C11 | observer_score | test_observer_score_and_fixed_observation |
| C12 | fixed_verdicts_preserve_defect | test_observer_score_and_fixed_observation; mutation test 12 calls the alias fixed_observation_preserves_defect |
| C14 | require_non_collapsing | test_collapsing_samples_are_rejected; mutation test 11 |

The invasive suite contains twelve paired mutations. Each test first injects
an invalid state or deceptive summary and then exercises the corresponding
recovery path.

### 4. Open obligations

Open obligations are retained even when they do not gate the honesty of the
current finite claims.

| ID | exact obligation | effect on this release |
|---|---|---|
| PL-025-6 | Construct a task-specific evaluator-adequacy result excluding constant evaluators, empty trace sets, trivial boundary slices, and nominally declared fields. | Blocks any claim that a green reading establishes real-system reliability; does not block the finite defect identities. |
| PL-025-7 | Define and justify a probabilistic adapter for expectation notation, conditional proposal laws, and log-space proposal defects. | The thin paper uses finite sums and makes no distributional-rate claim. |
| PL-025-8 | Mechanize the nonnegative-real exponential kernel or prove a transport from the integer theorem to the stated weighted carrier. | The integer reindexing is mechanized. Real weights stay open. |
| PL-025-9 | If role-readiness fields are used in future work, bind them to trace-level semantics. | The current thin implementation does not use declaration fields as theorem evidence. |

### 5. Closed historical obligations

PL-025-1 through PL-025-5 are retained as closed historical rows:

| ID | disposition |
|---|---|
| PL-025-1 | Closed for the declared integer difference $\Delta_P=p_{\rm composed}-p_{\rm product}$; the probabilistic/log-space extension remains PL-025-7. |
| PL-025-2 | Closed only as a type-discipline record; no empirical claim follows. |
| PL-025-3 | Closed as local type separation. |
| PL-025-4 | Closed partially for the fixed six-role count; semantic attachment remains under PL-025-9. |
| PL-025-5 | Closed as a feedback-record field theorem. |

### 6. Release rule

No open row may be rewritten as proved because tests, a PDF build, or a
checksum succeeds. The release is ready only when manuscript, this ledger,
Lean map, code tests, notebook executions, metadata, and final archive hashes
refer to the same bytes.

<a name="volume-iv"></a>

## Volume IV — Finite-Stage Solvability and Completion-Relative Obstruction

**Version:** 0.2.0

**Date:** 2026-10-15

**Repair date:** 2026-12-15

This ledger separates mathematical statements, definitions, implementation contracts, and interpretation. The structured `Mechanization` column identifies which rows have Lean 4 formalization support. A Lean theorem supports only the statement in its row. `overlap_dual_residual` is integer arithmetic. It does not quantify over probability distributions, and it is not an $L^1$ optimization theorem.

| ID | Statement | Type | Mechanization | Lean evidence | Python evidence | Status |
| --- | --- | --- | --- | --- | --- | --- |
| M1 | Moving-witness collision criterion on a finite complete state list: with one default output value extending each stage map off its image, $\neg\operatorname{FinDesc}(D)$ if and only if every stage has a colliding pair. An arbitrary non-enumerated carrier is not a separate Lean theorem. | theorem | LEAN | `LggrIV.finite_notFinDesc_iff_collisions` | `test_finite_descent_moving_witnesses` | checked |
| M2 | Finite-chain thread: one element of the last stage, pulled back along a finite list of transition maps, yields a nonempty compatible thread whose last entry is that element. Finiteness of the fibers is not used. The cofiltered nonemptiness statement is cited from Stacks Tag 086J and is outside this row. | theorem | LEAN | `LggrIV.finite_chain_limit_nonempty` | `test_finite_chain_thread` | checked |
| M3 | Explicit finite-stage solution: For $x_n = -\sum_{k=0}^{n-1} (-2)^k$, the identity $3x_n + 1 = (-2)^n$ holds for all $n \ge 1$; in particular $2^n \mid (3x_n + 1)$ (Local Green). | theorem | LEAN | `LggrIV.finite_stage_identity`, `LggrIV.finite_stage_divisibility` | `test_finite_stage_identity_and_divisibility` | checked |
| M3b | Repair cost: $3\|x_n\| = 2^n - (-1)^n$, so $c_n = (2^n - (-1)^n)/3$ equals $\|x_n\|$, and $\|x_n\| \le \|x_n + k 2^n\|$ for every integer $k$. | theorem | LEAN | `LggrIV.abs_x_formula`, `LggrIV.repairCost_eq_abs`, `LggrIV.repair_cost_minimum` | `test_original_carrier_repair_cost_finite_control` | checked |
| M3c | The Python loop $n = 1,\ldots,19$, including the shifts $k \in \{-10,\ldots,10\}$, is a finite control. It does not prove minimality for every $n$. | control | PYTHON | the Lean row M3b covers every $n$ | `test_original_carrier_repair_cost_finite_control` | checked as control |
| M4 | Sequence compatibility: $x_{n+1} - x_n = -(-2)^n$, so $x_{n+1} \equiv x_n \pmod{2^n}$, forming a compatible thread in $\varprojlim \mathbb{Z}/2^n\mathbb{Z}$. | theorem | LEAN | `LggrIV.thread_compatibility` | `test_stage_compatibility` | checked |
| M5 | Absence of integral global lift: There exists no integer $x \in \mathbb{Z}$ satisfying $2^n \mid (3x+1)$ for all $n \ge 1$ (Global Red in original carrier). | theorem | LEAN | `LggrIV.no_integral_global_solution` | `test_integral_global_red` | checked |
| M5b | For an integer $x$, the first failing stage is $v_2(3x+1)+1$. The postconditions are $(3x+1) \not\equiv 0 \pmod{2^n}$ and $(3x+1) \equiv 0 \pmod{2^{n-1}}$. `find_failing_stage_for_integer` returning `None` means the search did not find a failure inside its horizon. | formula | PYTHON | none | `test_first_failing_stage_is_exact_valuation` | checked |
| M6 | Completion solution and convergence: In $\mathbb{Z}_2$, $3$ is a unit and $3x+1=0$ has unique solution $x_\infty = -1/3 \in \mathbb{Z}_2$; the thread $(x_n \bmod 2^n)$ converges $2$-adically to $x_\infty$ (Completion Green). | classical theorem | PROSE / MATH | Standard 2-adic analysis (Koblitz). Classical result, reproduced in prose, not mechanized here. This deposit's Lean file does not construct $\mathbb{Z}_2$. | `test_p_adic_valuation_and_distance` | checked |
| M6b | For the specific class $\omega = [-1/3]$ in $\mathbb{Q}/\mathbb{Z}$, $3\omega = 0$, $\omega \neq 0$, and $2\omega \neq 0$. This is one arithmetic witness. It is not a classification of $\mathbb{Z}_2/\mathbb{Z}$. | remark | PYTHON | none | `test_specific_rational_class_has_order_three_arithmetic` | checked |
| M7a | `reflection_descent_criterion` unfolds `ReflectionDescent` by `rfl`. The unfolding does not prove that a preimage satisfies the original demand. | definition unfolding | LEAN | `LggrIV.reflection_descent_criterion` | `test_reflection_descent_classification` | checked |
| M7b | If image faithfulness holds, then for a completed point that already satisfies the completed demand, a valid original preimage exists exactly when some preimage exists. Injectivity of $\eta$ is not assumed. This is not the pointwise equivalence $R_X(x) \leftrightarrow R_{\widehat{X}}(\eta(x))$. | theorem | LEAN | `LggrIV.valid_reflection_iff` | none; the Lean statement is the witness | checked |
| M8a | Maximum overlap bound: for a finite list of families, `maxOverlap` is at most the length of the list. | theorem | LEAN | `LggrIV.overlap_dual_residual` | `test_overlap_certificate` | checked |
| M8b | Full overlap yields a common element: a nonempty list whose maximum overlap equals its length has an element common to every family. | theorem | LEAN | `LggrIV.overlap_dual_residual` | `test_overlap_certificate` | checked |
| M8c | Defined primal and dual integer expressions agree: `overlapPrimal B k = overlapMu B k - alphasSum B k`. When $k < B$ the primal equals $2((B:\mathrm{Int}) - k)$ and is positive. | theorem | LEAN | `LggrIV.overlap_dual_residual` | `test_overlap_certificate` | checked |
| M8d | On the probability simplex, for nonempty branch sets, the $L^1$ objective satisfies $J^* = 2(B - k^*)$. | theorem | PROSE | manuscript Proposition 5.4; not Lean | `test_overlap_certificate` checks the integer value, not a search over distributions | manuscript proof |
| M8e | Explicit rational dual inequalities on a concrete nonempty instance: infinity-norm, branch upper bound, sum lower bound, and zero gap. | implementation | PYTHON | none | `test_exact_dual_witness_feasibility_invariants` | checked |
| M8f | A general semidefinite program, or a moment-matrix certificate, for this overlap. | non-claim | NOT ESTABLISHED | none | the PSD field is removed; empty branches raise | not established |
| M8g | A general non-abelian derived-limit correspondence. | non-claim | NOT ESTABLISHED | none | image history is an observation, not this correspondence | not established |
| D1 | Finite descent definition: $\operatorname{FinDesc}(D) :\iff \exists i \in I, \exists d_i: X_i \to Y, D = d_i \circ \pi_i$. | definition | LEAN | `LggrIV.FinDesc` | `lggr_iv_core.try_stage_factor` | implemented |
| D2 | Cofiltered inverse system, compatible thread, and projective limit definitions. | definition | PROSE | Standard category theory | `lggr_iv_core.CompatibleThread` | implemented |
| D3 | Completed repair predicate packaged as `ReflectionDescent`: the completed demand holds and some preimage exists. | definition | LEAN | `LggrIV.ReflectionDescent` | `lggr_iv_core.classify_witness` | implemented |
| D4 | Mittag–Leffler condition for inverse systems of abelian groups indexed by a directed set. | definition | PROSE | Stacks Tag 07KV | not duplicated in Python | definition |
| D5 | Inspected image sizes are observations. Strict contraction and observed stabilization on the inspected stages are separate readings. Neither reading is a proof of Mittag–Leffler failure or of eventual stabilization. For $m=3$ and $k=0,\ldots,6$ the Heisenberg sizes are $[512, 32, 4, 1, 1, 1, 1]$, an initial contraction followed by observed stabilization. | diagnostic | PYTHON | none | `test_heisenberg_kappa_image_sizes_contract_then_stabilize` | checked |
| D6 | The two-leaf diagram, left fiber $\{1_K\}$ and right fiber $\{c\}$ with $c \neq 1_K$, has empty intersection. This is a finite compatibility obstruction. The indexing poset is not directed, so Stacks Tag 086J and Stacks Tag 07KV do not apply. | example | PROSE | none | `test_unsolvable_diagram_counterexample_correctly_obstructed_without_fallback` | checked |
| C1 | `intThread_injective`, `not_isIntegerThread_thirdThread`, and `dyadic_nonattainment` are cited from `fm/lean/Aleph/1.2.0.0.17.DyadicThreadTopologyPrices.lean` and are not reimplemented here. `third_spec` gives $3\cdot\mathrm{third}\, n \equiv 1 \pmod{2^n}$. This paper's thread satisfies $3x_n \equiv -1 \pmod{2^n}$. Python compares canonical residues of $x_n$ and $-\mathrm{third}\, n$ by a residue search. That sign reading is not a theorem of the Aleph file, which does not name $x_n$, and it is not an identification proved in this package. | citation | EXTERNAL | not copied | `test_stage_residue_matches_negative_of_plus_third_class` | cited |
| P1 | Principle of No Completion Laundering: Local-stage solvability or completion solvability does not establish original-carrier solvability. | operational rule | PROSE | none | none | binding |
| S1 | Diagnostic geometry fence: The arithmetic example is diagnostic mathematics of projective limits; it does not model physical spacetime quantization or quantum emergence. | scope fence | PROSE | none | none | binding |
| S2 | Representation limit fence: Moving-witness collisions under $\neg\operatorname{FinDesc}(D)$ reflect finite stage lossiness, not an ontological defect. Eventual pairwise separation is not uniform finite descent. | scope fence | PROSE | none | `test_finite_descent_moving_witnesses` | binding |
| S3 | No continuum extrapolation fence: Passing a countable tower of finite tests provides evidence only for those tests, not continuous limits. | scope fence | PROSE | none | none | binding |

### Formal Scope

The Lean formalization in [FiniteStages](lean4/LGGR/FiniteStages.lean) mechanizes M1 in its finite complete-list form, the finite-chain thread M2, the arithmetic claims M3, M3b, M4, and M5, the definition D1, the reflection predicate D3, its definitional unfolding M7a, and the image-faithfulness theorem M7b. The overlap theorem supports M8a, M8b, and M8c only. M8d is the manuscript proof of the simplex minimum. M8e is Python. M8f and M8g are not established. `stage_collision_witness` establishes that a collision blocks factorization on an arbitrary carrier, and `not_FinDesc_iff` is the factorization form of descent failure. The arbitrary non-enumerated carrier is not a separate Lean theorem. Stacks Tag 086J and Stacks Tag 07KV remain citations and do not apply to the nondirected branching diagram. The historical axiom census has 15 reports. Dependencies remain inside `Quot.sound` and `propext`. There is no `sorry` and no `admit`. The 2026-12-15 census was produced with Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

### Interpretation Scope

The arithmetic model over $\mathbb{Z} \to \mathbb{Z}/2^n\mathbb{Z}$ and its completion $\mathbb{Z}_2$ is a deterministic diagnostic tool demonstrating the mathematical decoupling of finite-stage solvability from original-carrier solvability. It does not license claims regarding physical quantum mechanics, spacetime ontology, or continuous evaluation systems. The finite Heisenberg image history and the branching diagram are not derived-limit certificates.

<a name="volume-v"></a>

## Volume V — Detection and Recovery in Finite Linear Evaluation Models

**Paper key:** `001_finite_obstruction_calculus/001_local_green_global_red_foundational_series/lggr_v_local_green_global_red`  
**Paper ID:** `lggr_v_local_green_global_red` (formerly `029_local_green_global_red` / `PO-029`)  
**Paper:** `paper.md`  
Identity: LGR · Canonical version: 1.3.2 (2026-10-15) · License: CC-BY-4.0  
Author: Jeremy H. Carroll  
Scope: This ledger classifies claims and maps each statement to its formal or computational evidence.

Claim types used here, in plain words: **PROVEN-MECHANIZED** means the
statement, at the stated generality, is a Lean 4 theorem whose axiom report
is within `{propext, Classical.choice, Quot.sound}`; **FINITE COMPUTATION**
means an exact finite-instance arithmetic replay exists in `code/python/` and is
pinned by exact rational equality in `code/python/tests/test_lgr_replay.py`.

**Python evidence ceiling.** We distinguish two Python suites in `code/python/`:
(1) The exact finite-instance replays (`code/python/lgr_replay.py` and
`code/python/tests/test_lgr_replay.py`), which compute strictly with standard-library
`fractions.Fraction` and integers (zero floats, zero numerical tolerances) to pin
every constant the note names.
(2) The numerical verification harness (`code/python/code_*.py` and `code/python/tests/test_*.py`),
which implements linear programming and duality certification in floating-point
arithmetic under declared tolerances.
Neither suite establishes for-all quantified theorems — no finite run can. The
note gives mathematical proofs of its stated results, with accompanying Lean 4
declarations for the abstract observer statements and explicit defect
calculations. The six-site graph realization is established by the assignment
and calculation in §3. Exact Python replays check the resulting finite-instance
arithmetic. The declaration map specifies the extent of formalization for each
result. The finite-dimensional quantitative recovery bound is proved in prose by compactness, under finite-dimensionality of the realizable defect space; it is not Lean-mechanized.

**Lean bindings.** [RationalProjections](lean4/LGGR/RationalProjections.lean)
and [ObserverVisibility](lean4/LGGR/ObserverVisibility.lean) contain the
Volume V proofs. From the research program directory, run:

```sh
(cd lean4 && lake build LGGR.RationalProjections LGGR.ObserverVisibility)
```

### Claim matrix

Lean names below are fully qualified in `ObserverVisibility` or `MinkowskiRepair`. The repair section highlights 19 rational results. Cycle, holonomy, redundancy, non-linear, and zero-repair norm-chain developments in the observer source are supplementary, not additional numbered theorems in the current manuscript.
Python names refer to `code/python/lgr_replay.py`, `code/python/tests/test_lgr_replay.py`,
and the numerical suite under `code/python/`.

| ID | Claim | Type | Hypotheses / scope | Lean source file | Lean declaration | Python replay |
| --- | --- | --- | --- | --- | --- | --- |
| LGR-T1 | Every evaluator score is bounded by the global inconsistency, `J^a(s) <= I(s)`; hence global consistency forces every evaluator green | PROVEN-MECHANIZED | Arbitrary finite interface set, seminormed fibers, contractive measurements | `lean4/LGGR/ObserverVisibility.lean` | `ObserverVisibility.tally_le_rawNorm`, `ObserverVisibility.localGreen_of_globalGreen` | None needed: an inequality over arbitrary carriers is not a finite computation. Recorded as *mechanized general statement, no finite replay applicable*. |
| LGR-T2 | The family is All-Green iff every interface defect lies in that interface's blind spot (joint watcher kernel) | PROVEN-MECHANIZED | Same generality as LGR-T1 | `lean4/LGGR/ObserverVisibility.lean` | `ObserverVisibility.allGreen_iff_kernel` | `test_lgr_replay.py::test_coupled_blind_spots_nontrivial` exercises the kernel-membership direction on a finite instance (a nonzero blind-spot vector measured as 0). |
| LGR-MSC | Master Soundness Criterion: All-Green forces `I = 0` iff `im(D) ∩ prod_e K_e = {0}` | PROVEN-MECHANIZED, CONDITIONAL | Explicit `hnorm_zero` on the supplied realizable set; the displayed equality also uses `0 ∈ im(D)`. Not arbitrary seminormed fibers without separation. | `lean4/LGGR/ObserverVisibility.lean` | `ObserverVisibility.master_soundness_iff` | No finite replay of the general iff is claimed; the sufficient condition and coupled example are separate instances. |
| LGR-T3 | Three-patch witness: 6 sites (3 component, 3 overlap), 6 interfaces, every one watched, All-Green, yet `I = 6` (at scale 1) | PROVEN-MECHANIZED (Edge) + PROSE-REALIZED (Graph) + FINITE COMPUTATION | The explicit six-site system ($s(u_i) = \lambda e_i, s(x_{ij}) = 0$, identity translations); per-edge cochain scaling mechanized; six-site graph realization established in prose; resulting edge-cochain arithmetic checked by exact rational replay | `lean4/LGGR/ObserverVisibility.lean` | `ObserverVisibility.ThreePatch.three_patch_witness`, `ObserverVisibility.ThreePatch.rawNorm_scaled`, `ObserverVisibility.ThreePatch.scaledDefect_is_section_defect` | `three_patch_*` in `lgr_replay.py`; tests pin `I == Fraction(6)` exactly and `J == (0, 0, 0)` exactly (`test_lgr_replay.py::test_three_patch_I_is_exactly_6`, `test_lgr_replay.py::test_three_patch_all_green`, `test_lgr_replay.py::test_three_patch_every_interface_watched`). |
| LGR-T4 | Scaling: `I(s_lam) = 6\|lam\|` exactly; **no finite-valued function** `f` satisfies `I(s) <= f(max_a J^a(s))` over this family | PROVEN-MECHANIZED + FINITE COMPUTATION | The fixed witness family of LGR-T3; the no-recovery statement quantifies over all finite-valued functions `f` | `lean4/LGGR/ObserverVisibility.lean` | `ObserverVisibility.ThreePatch.no_recovery_modulus`, `ObserverVisibility.ThreePatch.vector_no_recovery_modulus` | `test_lgr_replay.py::test_scaling_is_six_lambda` pins `6*\|lam\|` at exact Fraction scales including a negative one; `test_lgr_replay.py::test_no_recovery_witness_defeats_f` replays the Lean witness `lam = (\|f0\|+1)/6`: All-Green and `I > f0`. |
| LGR-T5 | Full coverage + trivial joint kernel on every interface => All-Green implies `I(s) = 0`; and joint triviality implies coverage given a non-zero vector on each fiber | PROVEN-MECHANIZED | Arbitrary carriers, as LGR-T1; for the coverage consequence (`coverage_of_jointTrivial`), requires a non-trivial fiber ($v \ne 0$) | `lean4/LGGR/ObserverVisibility.lean` | `ObserverVisibility.rawNorm_eq_zero_of_allGreen`, `ObserverVisibility.coverage_of_jointTrivial` | No finite replay applicable (general statement); noted as such. |
| LGR-T5B | Finite-dimensional quantitative recovery: soundness implies a finite $C>0$ with $I(s)\le C\max_\alpha J^\alpha(s)$. For nonzero $Y=\operatorname{im}D$, $c=\min_{\omega\in Y,\|\omega\|_{1,E}=1}p(\omega)>0$ and $C=c^{-1}$ | PROVED IN PROSE — FINITE-DIMENSIONAL — NOT LEAN-MECHANIZED | Fixed finite-dimensional realizable defect space $Y$, normed fibers, continuous linear measurements, soundness. If $Y=\{0\}$ use $C=1$; the normalized infimum over $I(s)=1$ is asserted only for nonzero $Y$ | None | None; written compactness proof in §4 | `compute_recovery_constant` is an ambient edgewise-injectivity SVD sufficient-condition helper, not this optimum; it may return infinity when recovery holds through coupling. |
| LGR-T6 | Coupled two-edge witness: full coverage, nontrivial blind spot on **every** interface, yet All-Green forces `I = 0` — so the LGR-T5 condition is sufficient but **not** necessary | PROVEN-MECHANIZED + FINITE COMPUTATION | The explicit coupled system (zero restrictions through one shared site; section-realized defects) | `lean4/LGGR/ObserverVisibility.lean` | `ObserverVisibility.Coupled.full_coverage`, `ObserverVisibility.Coupled.joint_kernel_nontrivial`, `ObserverVisibility.Coupled.allGreen_forces_zero` | Tests pin: both edge defects equal `-s(x)` (`test_coupled_defects_are_coupled`), tallies $(\lvert s(x)_1\rvert, \lvert s(x)_0\rvert)$ under the replay convention where watcher 0 reads coordinate 1 and watcher 1 reads coordinate 0 (transposing the two evaluators from the manuscript convention $(\lvert s(x)_0\rvert, \lvert s(x)_1\rvert)$; pinned by `test_coupled_tallies_read_the_other_coordinate`), zero tallies force `s(x) = 0` hence `I = 0` plus the contrapositive (`test_coupled_all_green_forces_zero`), and a nonzero blind-spot vector measured as 0 (`test_coupled_blind_spots_nontrivial`). |
| LGR-R1 | Irreparability remark: on the scalar coupled system, `omega = (1, -1)` is outside `im(D)`, with quotient projection `Phi(omega) = inf_t | | omega - Dt | | _1 = 2` attained at `alpha = 0`; distinct from section defects where`Phi(Delta(s)) = 0` | PROVEN-MECHANIZED + FINITE COMPUTATION | The scalar coupled diagram; repairs range over all overlap values | `lean4/LGGR/ObserverVisibility.lean` | `ObserverVisibility.QuotientWitness.repair_mass_ge_two`, `ObserverVisibility.QuotientWitness.repair_mass_attained`, `ObserverVisibility.QuotientWitness.omega_not_exact` | `test_repair_mass_min_is_exactly_2` pins mass `>= 2` on sampled exact alphas, mass `== 2` at `alpha = 0`, and `phi_lower_bound() == Fraction(2)`; `test_omega_not_exact` pins non-exactness. |
| LGR-R2 | Infimal Minkowski repair distances: for `omega = (1, -1)` and residual `r(alpha) = (1+alpha, alpha-1)`, `Phi_1 = 2`, the squared Euclidean infimum is `2` (named `Phi_2 = sqrt(2)`), and `Phi_infinity = 1`. The value 2 is attained on `[-1, 1]`; the squared value `2` and the value `1` are attained only at `alpha = 0` | PROVED IN PROSE (REAL) + MECHANIZED RATIONAL IDENTITIES + FINITE COMPUTATION | Real repairs in the prose proof; rational repairs in Lean and Fraction replay. One cochain and the diagonal repair line `{(-alpha, -alpha)}`. Not a general norm or a non-diagonal image. `sqrt(2)` names the positive square root of the proved square `2`; the real square-root conclusion is proved in prose and not mechanized here. `quotient_attained_minkowski_chain` evaluates only at `alpha = 0` and is not this infimum. Every scalar pair on this image is LGR-R3 | `lean4/LGGR/RationalProjections.lean` | `MinkowskiRepair.r2_l1_iff`, `MinkowskiRepair.r2_l2_sq_iff`, `MinkowskiRepair.r2_linf_iff` | `diag_closed(1, -1)` and `diag_residual` in `lgr_replay.py`; `test_r2_recovers_from_diagonal_closed_form` and `test_diagonal_off_image_is_strict` |
| LGR-R3 | Minkowski distances of a stated scalar cochain: on the same diagonal image `{(-alpha, -alpha)}`, for `omega = (a, b)` with residual `r(alpha) = (a+alpha, b+alpha)`, `Phi_1 = |a-b|` attained for every `alpha` in `[-max(a,b), -min(a,b)]`, the squared Euclidean infimum is `(a-b)^2/2` (named `Phi_2 = |a-b|/sqrt(2)`), and `Phi_infinity = |a-b|/2` attained only at `alpha = -(a+b)/2`. The three distances vanish if and only if `a = b`. The pair `(1, -1)` recovers LGR-R2. Zero-repair equality: `p = 1` iff `ab <= 0`, and the squared `p = 2` norm and `p = infinity` iff `b = -a` | PROVED IN PROSE (REAL) + MECHANIZED RATIONAL IDENTITIES + FINITE COMPUTATION | Every real pair in the prose proof; rational pairs in Lean and Fraction replay, on that one diagonal repair line. Not a norm outside `{1, 2, infinity}`, not a non-diagonal image, not a third component, and not a vector-valued fiber. `sqrt(2)` names the positive square root of the proved square. Outside the sign conditions, the zero-repair evaluation remains only an upper bound | `lean4/LGGR/RationalProjections.lean` | `MinkowskiRepair.diag_l1_iff`, `MinkowskiRepair.diag_l2_sq_iff`, `MinkowskiRepair.diag_linf_iff`, `MinkowskiRepair.diag_zero_l1_iff`, `MinkowskiRepair.diag_zero_l2_iff`, `MinkowskiRepair.diag_zero_linf_iff`, `MinkowskiRepair.diag_vanish_iff` | `diag_closed`, `diag_residual`, and `zero_repair_norm` in `lgr_replay.py`; `test_diagonal_vanishes_only_when_coordinates_agree` and `test_zero_repair_matches_diagonal_only_on_the_stated_signs` |
| LGR-R4 | Minkowski distances on one non-diagonal line: on `{(-alpha, -2alpha)}`, for `omega = (a, b)` with residual `r(alpha) = (a+alpha, b+2alpha)`, `Phi_1 = |2a-b|/2` attained only at `alpha = -b/2`, the squared Euclidean infimum is `(2a-b)^2/5` (named `Phi_2 = |2a-b|/sqrt(5)`) attained only at `alpha = -(a+2b)/5`, and `Phi_infinity = |2a-b|/3` attained only at `alpha = -(a+b)/3`. The three distances vanish, and the three attainment sets coincide, if and only if `b = 2a`. The pair `(1, -1)` gives `3/2`, squared value `9/5`, and `1`. Zero-repair equality: `p = 1` iff `b = 0`, squared `p = 2` iff `a + 2b = 0`, and `p = infinity` iff `a + b = 0` | PROVED IN PROSE (REAL) + MECHANIZED RATIONAL IDENTITIES + FINITE COMPUTATION | Every real pair in the prose proof; rational pairs in Lean and Fraction replay, on that one line through the origin in the direction `(-1, -2)`. Not the scalar coupled diagonal image, not a second direction, not a norm outside `{1, 2, infinity}`, not a third component, and not a vector-valued fiber. `sqrt(5)` names the positive square root of the proved square. Outside the three linear conditions, the zero-repair evaluation remains only an upper bound | `lean4/LGGR/RationalProjections.lean` | `MinkowskiRepair.skew_l1_iff`, `MinkowskiRepair.skew_l2_sq_iff`, `MinkowskiRepair.skew_linf_iff`, `MinkowskiRepair.skew_vanish_iff`, `MinkowskiRepair.skew_points_coincide_iff`, `MinkowskiRepair.skew_pair_values`, `MinkowskiRepair.skew_zero_l1_iff`, `MinkowskiRepair.skew_zero_l2_iff`, `MinkowskiRepair.skew_zero_linf_iff` | `skew_closed`, `skew_residual`, and `zero_repair_norm` in `lgr_replay.py`; `test_skew_pair_attains_the_three_closed_values`, `test_skew_vanishes_only_on_the_double_line`, and `test_zero_repair_matches_skew_only_on_the_stated_lines` |

### Scope, exactly

Mirroring the note's §6: **LGR-T1, LGR-T2, LGR-T5** are proved over
*arbitrary* finite interface sets, seminormed state spaces, and contractive
measurements — not only the witnesses. **LGR-T5B** is proved in prose by compactness on the finite-dimensional realizable defect space, including a separate zero-space branch; it is not Lean-mechanized. **LGR-T3, LGR-T4,
LGR-T6, LGR-R1, LGR-R2, LGR-R3, LGR-R4** are the explicit finite systems described, with their exact
constants. **LGR-R2**, **LGR-R3**, and **LGR-R4** have written proofs over the reals and rational identities in `lean4/LGGR/RationalProjections.lean`, with Fraction replays. Their real infima and square-root formulas are not Lean-mechanized here. The symbols $\sqrt{2}$ and $\sqrt{5}$ name positive square roots of proved squares. **LGR-R3** covers every real pair in prose and every rational pair in Lean on the diagonal image of **LGR-R2**; it is not a non-diagonal image. **LGR-R4** covers every real pair in prose and every rational pair in Lean on the one line through the origin in the direction `(-1, -2)`. It is not a second direction.

**LGR-MSC** additionally requires `hnorm_zero`: zero raw norm detects the
zero cochain on the supplied set. For arbitrary cochain subsets $S$, the formal
statement establishes that every member of $S$ in the joint kernel is zero ($S \cap K \subseteq \{0\}$);
its set-equality specialization $S \cap K = \{0\}$ requires that zero belongs to that set ($0 \in S$),
which holds for linear subspaces such as $S = \operatorname{im}(D)$. The earlier claim of the same unconditional
seminormed generality as LGR-T1 is withdrawn.

The load-bearing words each point at the Lean declaration that earns them:

* "**no finite-valued function**" (LGR-T4) — `ThreePatch.no_recovery_modulus` quantifies
  over every `f : ℝ → ℝ` and produces, for each, an All-Green
  section-realized defect family with `f 0 < I`. The joint strengthening —
  no `F` of the full score vector either — is
  `ObserverVisibility.ThreePatch.vector_no_recovery_modulus`, quantifying over every `F : (Fin 3 → ℝ) → ℝ`. The earlier claim that
  metric rescaling escapes this theorem is withdrawn. The finite-valued
  restriction excludes the vacuous extended-real upper bound `+∞`.
* "**sufficient but not necessary**" (LGR-T5/T6) — sufficiency is
  `rawNorm_eq_zero_of_allGreen`; failure of necessity is the conjunction
  `Coupled.full_coverage` + `Coupled.joint_kernel_nontrivial` +
  `Coupled.allGreen_forces_zero`, unified by `master_soundness_iff`.
* "**nontrivial fiber for coverage**" (LGR-T5) — `coverage_of_jointTrivial` requires
  the explicit hypothesis `hv : v ≠ 0`. If an interface fiber is zero-dimensional ($F(e)=\{0\}$),
  any defect on that interface is trivially zero even if completely unwatched; nontriviality
  ensures the existence of a non-zero witness vector to detect the presence of a watcher.
* "**exactly 2**" (LGR-R1) — lower bound `repair_mass_ge_two` for every
  repair, attainment `repair_mass_attained` at the zero repair. The test cochain
  $\omega = (1, -1) \notin \operatorname{im} D$ has $\Phi(\omega) = 2 > 0$, whereas
  every valid section defect satisfies $\Phi(\Delta(s)) = 0$.
* "**section defect mechanization**" (LGR-T3) — `scaledDefect_is_section_defect`
  formalizes the per-edge algebraic cochain identity $v = v - 0$ directly on edge-indexed vectors;
  it is distinguished from a formalization of an incidence boundary operator on a full six-site assignment graph.
* "**Minkowski chain at zero repair**" — `MinkowskiQuotient.quotient_attained_minkowski_chain`
  evaluates the residual norms at the zero repair candidate $\alpha = 0$ (yielding $1, \sqrt{2}, 2$ and their chain order).
  That declaration does not establish those values are infima. **LGR-R2** is the rational triple
  $\Phi_1=2$ on $[-1,1]$, squared Euclidean infimum $2$, and $\Phi_\infty=1$ only at $\alpha=0$, in `MinkowskiRepair.r2_l1_iff`, `r2_l2_sq_iff`, and `r2_linf_iff`.
  The $\ell^1$ lower bound $\ge 2$ remains `repair_mass_ge_two`. The symbol $\sqrt{2}$ names the positive square root of the proved square.
  **LGR-R3** extends the same three norms from $\omega=(1,-1)$ to every rational pair on that diagonal image, with formulas $|a-b|$, squared value $(a-b)^2/2$, and $|a-b|/2$. For a general pair, the zero-repair numbers $\|(a,b)\|_p$ remain upper bounds unless $ab\le 0$ (for $p=1$) or $b=-a$ (for the squared $p=2$ norm and for $p=\infty$).
  **LGR-R4** computes the same three norms on the different line $\{(-\alpha,-2\alpha)\}$, with formulas $|2a-b|/2$, squared value $(2a-b)^2/5$, and $|2a-b|/3$, attained only on the singletons $\{-b/2\}$, $\{-(a+2b)/5\}$, and $\{-(a+b)/3\}$. It does not identify that line with the scalar coupled image. For a general pair, the zero-repair numbers $\|(a,b)\|_p$ remain upper bounds unless $b=0$ (for $p=1$), $a+2b=0$ (for the squared $p=2$ norm), or $a+b=0$ (for $p=\infty$).
* "**Pointwise non-linear lower bound**" — `NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound`
  specializes an assumed global lower bound to a single pair $(\omega, m)$ pointwise; it does not quantify over a repair set
  or take an infimum, nor does it require $c > 0$ as a formal hypothesis.
* The note's §5 use of "**forced**" (about the additive form of `I`)
  carries its conditional scope — "the axioms under which" — and is the
  anchor paper's claim (version DOI 10.5281/zenodo.22289548; concept DOI 10.5281/zenodo.18896776), not this note's.

### Packaging-time evidence receipts (actual output)

Test run (2026-08-31, deposit root, Python 3.x standard library only):

```text
$ python -m unittest discover -s code -p "test_lgr_replay.py"
...........
----------------------------------------------------------------------
Ran 11 tests in 0.001s

OK
```

Replay receipt (`python code/lgr_replay.py`):

```text
I=6 J=[0, 0, 0] coverage=full 6lam-checks=pass coupled=forced phi=2
```

See the theorem dependency report below.


### Repository maintenance evidence boundary (2026-12-15)

The sharp coupled constant 4 is a prose consequence of the existing witness:
2(|x|+|y|) <= 4 max(|x|,|y|), with equality at (1,1). The numerical helper
`compute_realizable_recovery_bound` estimates a sufficient bound via an SVD
of Q restricted to the realizable space; it has no exact certification authority.
The integer and rational canonical Lean witnesses are related specializations,
not interchangeable with a real-valued graph construction; no new Lean binding
or fresh axiom census is claimed here.

For future statement-owner audit: writing Y=im D and H=Y intersect ker Q,
rank-nullity gives dim H=rank D-rank(QD). An added linear map R restores
soundness iff its restriction to H is injective, hence dim H arbitrary scalar
probes are necessary and sufficient if all linear probes are available.
The quotient class descends through the full linear Q iff ker Q is contained
in Y (subtract equal observations); for closed Y this is also equivalent to
recoverability of distance to Y. These are prose arguments, not newly
mechanized declarations. Restricted probes and norm-score readouts require
separate analysis. No authority promotion.

### Lean review of observer visibility

**Statement** Raw norm separates cochains in normed fibers.

**Holds On (Terms)** Finite edge set, normed additive fibers and pointwise norm bounds.

**Discharges / Extends** LGR-MSC now derives separation on every subset in this case. Seminormed fibers still require separation on the chosen subset.

**Counterexamples / Excluded Scope** Absolute value identifies 1 and −1. A trivial zero fiber alone cannot establish injectivity for nonlinear observations.

**Lean / Rust / Receipt Pointers** Reviewed from `003d5511eb9d9bc684f4204963dfc43baf02db46`. See [the observer source](lean4/LGGR/ObserverVisibility.lean) and [the archived dependency report](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-094-LGGR-V/lean4/axiom_report.txt) for 151 named theorems checked with Lean 4.35.0 and warnings treated as errors. New checks include `normed_soundness_iff`, `zero_detection_without_injectivity`.

<a name="volume-vi"></a>

## Volume VI — Blind Spots Under Nonlinear Aggregation and Adjoint Probing

- **Paper:** `lggr_vi_nonlinear_aggregation_and_adjoint_probing`
- **Version:** 0.1.1
- **Date:** 2026-10-15

| ID | Type | Mechanization | Claim | Manuscript | Support | Scope |
|---|---|---|---|---|---|---|
| `LGGRVI-C01` | `[PROVED] theorem` | `LEAN_FULL` | Equal observations remain equal after every deterministic observation-only postprocessor. | Theorem 1 | `lean4/LGGR/GramProbes.lean::postprocessing_invariance`; Python postprocessor test | Arbitrary types and deterministic functions. |
| `LGGRVI-C02` | `[PROVED] theorem` | `LEAN_FULL` | A zero-preserving postprocessor accepts every state observationally equivalent to the zero state. | Corollary 1 | `lean4/LGGR/GramProbes.lean::zero_preserving_accepts_hidden`; Python unanimous and k-of-n tests | The verdict sees only `Qx`. |
| `LGGRVI-C03` | `[CLASSICAL] classical background` | `N/A` | The Euclidean cylinder bound stays visible as classical SVD background. It is not mechanized here. | Theorem 2 | SVD paragraph remains in the manuscript. `cylinder_radius` is a float helper, not the proof. | Real singular values are outside the rational Lean development. |
| `LGGRVI-C04` | `[PROVED] theorem` | `LEAN_FULL` | For every finite rational matrix, `Hx = 0` exactly when `Qx = 0`. | Theorem 3 | `lean4/LGGR/GramProbes.lean::gram_kernel_iff` and `gram_detectable_iff`; `test_exact_rational_identities_call_shipped_checkers` | Finite rational matrices. `range(H) = (ker Q)` orthogonal complement is outside the rational Lean formalization. |
| `LGGRVI-C05` | `[PROVED] theorem` | `LEAN_FULL` | The centered two-query derivative of one-half the squared observation equals the Gram pairing for every nonzero rational step. | Theorem 4 | `lean4/LGGR/GramProbes.lean::centered_directional_identity`; `test_exact_rational_identities_call_shipped_checkers` | Exact rational identity. The float step `1e-5` check is numerical only. |
| `LGGRVI-C06` | `[PROVED] theorem` | `LEAN_FULL` | Averaging the centered sign probe over the full cube recovers each coordinate of `Hx`. | Theorem 5 | `lean4/LGGR/GramProbes.lean::sign_cube_recovers`; `test_exact_rational_identities_call_shipped_checkers` | Full finite sign cube. A random subsample is not this theorem. |
| `LGGRVI-C07` | `[COMPUTED] computation` | `PYTHON` | The reference hidden vector is accepted, becomes visible after one watcher-coefficient mutation, and is hidden again after restoration. | §5 | `test_mutation_breaks_and_restoration_recovers_kernel_claim` | One declared finite fixture; not a general mutation-detection rate. |

No claim in this ledger depends on a live language-model response, a cached
provider receipt, a distributed protocol, a Byzantine bound, a transformer
model, or a topological construction.

### Lean review of `GramProbes.lean`

**Statement** Full sign averaging recovers the Gram response.

**Holds On (Terms)** Rational matrices, a nonzero step and uniform weights over the entire cube.

**Discharges / Extends** C04–C06 recover the response. Recovering the input would require controlling the kernel.

**Counterexamples / Excluded Scope** For the row (1,−1) and input (1,0), the all-positive direction returns zero. With step zero even the identity measurement fails. An arbitrary return map can erase a visible measurement.

**Lean / Rust / Receipt Pointers** Reviewed from `e81919ddcd494bf57ab7d34e2cae2a6489935c3d`. See [the source](lean4/LGGR/GramProbes.lean) and [the archived dependency report](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-095-LGGR-VI/lean4/AXIOM_REPORT.txt) for 49 named theorems checked with Lean 4.35.0 and warnings treated as errors. New checks include `single_sign_can_miss`, `zero_step_fails`, `arbitrary_return_map_can_erase`.

<a name="volume-vii"></a>

## Volume VII — Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition

**Paper ID:** `lggr_vii_projection_residuals_and_witness_composition`


**AuthorityEffect:** `None`  
**Date:** 2026-10-23  
**Lean 4 Toolchain:** `leanprover/lean4:v4.35.0`

| Claim ID | Section | Claim Summary | Claim Type | Lean 4 Binding (`lean4/LGGR/FiberBounds.lean`) | Python Binding (`code/python/tests/test_lggr_vii_core.py`) | Status |
|---|---|---|---|---|---|---|
| `C-01` | §2 | Report collision $(x, y)$ with $p(x)=p(y)$ and $q(x)\ne q(y)$ refutes any decoder $D \circ p = q$. | `LEAN4_PROOF` | `LggrVII.collision_blocks_factorization` | Retired historical root bridge; Lean declaration only | Verified |
| `C-02` | §2 | Deterministic postprocessing $f : A \to A'$ preserves report collisions. | `LEAN4_PROOF` | `LggrVII.postprocessing_preserves_collision` | `test_observer_minimax_and_evidence_preserving_predictor` | Verified |
| `C-03` | §2 | Any report-only evaluator $E : A \to B$ disagrees with $q$ on at least one member of a colliding pair. | `LEAN4_PROOF` | `LggrVII.verdict_ceiling_on_collision` | `test_observer_minimax_and_evidence_preserving_predictor` | Verified |
| `C-04` | §2 | Boolean evaluator defect $\Delta_E = E_g - E_1 E_2$ lies in $\{-1, 0, 1\}$ and equals $-1$ iff $(E_1, E_2, E_g) = (1, 1, 0)$. | `LEAN4_PROOF` | `LggrVII.evalDefect_partition` | Retired historical root bridge; Lean declaration only | Verified |
| `C-05` | §3 | Two-step and three-step signed state increments telescope to $x_n - x_0$. | `LEAN4_PROOF` | `LggrVII.two_step_telescope`, `LggrVII.three_step_telescope` | Retired historical root bridge; Lean declaration only | Verified |
| `C-06` | §3 | Local step bounds ($|\Delta x_i| \le 1$) do not imply cumulative endpoint bound ($|x_2 - x_0| \le 1$) on $(0, 1, 2)$. | `LEAN4_PROOF` | `LggrVII.local_steps_do_not_imply_endpoint_bound` | Retired historical root bridge; Lean declaration only | Verified |
| `C-07` | §3 | `EveryPrefixBounded3` implies `EndpointBounded`, and the excursion history $(0, 1, 2, 1)$ separates the converse. | `LEAN4_PROOF` | `LggrVII.every_prefix_strictly_stronger_than_endpoint` | Retired historical root bridge; Lean declaration only | Verified |
| `C-08` | §3 | Good history $(0, 1, 0)$ and bad history $(0, 1, 2)$ collide under unsigned step-magnitude reports $(1, 1)$. | `LEAN4_PROOF` | `LggrVII.unsigned_report_collision_good_vs_bad` | Retired historical root bridge; Lean declaration only | Verified |
| `C-09` | §4 | Dual annihilator $z = (1, 1, -1)$ and primal potential $(0, 1, 2)$ certify $\min_{x \in \mathbb{Z}^3} \|(1,1,1) - D_0 x\|_1 = 1$. | `LEAN4_PROOF` | `LggrVII.triangle_l1_primal_dual_optimality` | Retired historical root bridge; Lean declaration only | Verified |
| `C-10` | §4 | $D_1 D_0 = 0$; $D_1(1, 1, 1) = 1 \ne 0$ (closure failure on filled triangle); budget vector $(1, 1, 2) = D_0(0, 1, 2)$ is exact. | `LEAN4_PROOF` | `LggrVII.filled_triangle_closure_vs_budget_exactness` | Retired historical root bridge; Lean declaration only | Verified |
| `C-11` | §4 | Left-inverse chain retraction ($G_1 D_T = D_S G_0$, $G_1 F_1 = I$) pulls back repairs and reflects source nonrepairability. | `LEAN4_PROOF` | `LggrVII.retraction_reflects_repair_and_obstruction` | Retired historical root bridge; Lean declaration only | Verified |
| `C-12` | §5.1 | On a two-point fiber with target values $a \le b$, any prediction $z$ incurs $2\max(|a-z|, |b-z|) \ge b - a$, with equality at an integral midpoint for even gaps. The integer radius rounds up for odd gaps. | `LEAN4_PROOF` | `LggrVII.observer_fiber_two_point_minimax` | `test_observer_minimax_and_evidence_preserving_predictor` | Verified |
| `C-13` | §5.2 | Scaled $m$-context packing identity $U - R = S - (mN - N)$ and conditional bound $CF(p) \le (m - 1) N(q)$. | `LEAN_ARITHMETIC` + `CODE_DEMO_PYTHON` | `LggrVII.contextual_fraction_packing_mass_identity` | `test_constructive_m_context_packing_bound` | Verified |
| `C-14` | §5.2 | Three-party no-signalling table $p_*$ satisfies $CF(p_*) = 19/64 > 2N_{\min}(p_*) = 25/128$ and reverses order against $Q_{5/8}$. | `LEAN_ARITHMETIC` + `EXACT_CERTIFICATE_PYTHON` | `LggrVII.ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal` | `test_pstar_no_signalling_and_cf_gt_2n_separation` | Verified |

### Integration correction (2026-12-15)

C-13's Lean declaration assumes the packing mass inequality; the Python construction checks a supplied finite incidence instance. C-14's deposited Lean theorem proves arithmetic of supplied constants, not LP optimality. The canonical `fm/lean/Math/WitnessedDifference/CfNegativeMassFixtures.lean` establishes `pstar_packing_optimum`, `pstar_nmin_optimum`, `q58_packing_optimum`, and `q58_nmin_optimum` for rational feasible points. The Python companion now checks the matching table and both primal/dual pairs exactly, rather than assigning optimal values. The retired root `lggr` Python bridge is not restored. Historical Verified labels are not a fresh build receipt.

### Lean review of `FiberBounds.lean`

**Statement** Collision freedom permits a total decoder given a default answer. The optimal integer worst-case absolute error on two ordered targets is the ceiling of half their gap.

**Holds On (Terms)** Deterministic reports and a nonempty answer type for the converse. The predictor chooses one integer for both targets.

**Discharges / Extends** C01 gains a converse and C12 covers odd gaps. C13 assumes the packing bound. C14 compares supplied numbers.

**Counterexamples / Excluded Scope** With empty state and answer types and one possible report, no pair collides and no total decoder exists. Targets 0 and 1 require integer error 1 despite half-gap 1/2.

**Lean / Rust / Receipt Pointers** Reviewed from `e81919ddcd494bf57ab7d34e2cae2a6489935c3d`. See [the source](lean4/LGGR/FiberBounds.lean) and [the archived dependency check](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-096-LGGR-VII/lean4/CheckAxioms.lean) for 18 named theorems checked with Lean 4.35.0 and warnings treated as errors. New checks include `factorization_iff_no_collision`, `empty_decoder_obstruction`, `integer_radius_iff`.

<a name="volume-viii"></a>

## Volume VIII — Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing

**Paper ID:** `lggr_viii_online_streaming_discovery_and_runtime_gluing`


**AuthorityEffect:** `None`  
**Date:** 2026-10-24  
**Lean 4 Toolchain:** `leanprover/lean4:v4.35.0`

| Claim ID | Section | Formal Statement / Summary | Claim Type | Bound Artifact / Proof | Python Binding (`code/python/tests/test_lggr_viii_core.py`) | Verification Status |
|---|---|---|---|---|---|---|
| `C-01` | §2 | Monotonicity of report-fiber collisions under streaming trace extensions: `HasCollision p q T → (∀ z, z ∈ T → z ∈ T') → HasCollision p q T'`. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.collision_monotonicity`) | `test_online_fiber_collision_detector` | Verified |
| `C-02` | §2 | Deterministic postprocessing preserves streaming report collisions: `HasCollision p q T → HasCollision (f ∘ p) q T`. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.postprocessing_preserves_streaming_collision`) | `test_postprocessing_preserves_streaming_collision` | Verified |
| `C-03` | §2 | Report-only streaming monitor verdict ceiling on colliding fibers: `HasCollision p q T → ∃ x ∈ T, E (p x) ≠ q x`. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.streaming_verdict_ceiling`) | `test_streaming_verdict_ceiling` | Verified |
| `C-04` | §3 | Streaming evaluator defect trichotomy $\Delta_E = E_{g,k} - L_k \in \{-1, 0, 1\}$, with $\Delta_E = -1 \iff (L_k = \mathrm{true} \wedge E_{g,k} = \mathrm{false})$ (NGD: local green, global red). | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.streaming_evalDefect_partition`) | `test_streaming_defect_tracking` | Verified |
| `C-05` | §3 | Exact telescoping of signed step differences over arbitrary-length streaming chains: $\sum_{i=1}^n (x_i - x_{i-1}) = x_n - x_0$. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.streaming_chain_telescoping`) | `test_streaming_chain_telescoping` | Verified |
| `C-06` | §3 | Strict separation between online every-prefix admissibility vs endpoint admissibility, separated by excursion trace $[0, 1, 2, 1]$ with budget $B = 1$. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.online_prefix_strictly_stronger_than_endpoint`) | `test_online_prefix_vs_endpoint` | Verified |
| `C-07` | §3 | Monotonicity of prefix budget violation: $\neg \mathrm{PrefixBounded}(B, H) \to \forall H',\ \neg \mathrm{PrefixBounded}(B, H ++ H')$, permitting early rejection of the fixed prefix requirement. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.prefix_violation_monotonicity`) | `test_early_stopping_soundness` | Verified |
| `C-08` | §3 | Streaming unsigned step-magnitude report collision: safe history $[0, 1, 0]$ and excursion history $[0, 1, 2]$ yield identical unsigned reports $[1, 1]$ while diverging on endpoint query. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.streaming_unsigned_report_collision`) | `test_streaming_unsigned_report_collision` | Verified |
| `C-09` | §4 | Two-edge integer chains have zero circulation $D_1 = 0$, exact potential $(0, h_1, h_1 + h_2)$, and zero $\ell^1$ repair cost. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.open_chain_exactness`) | `test_open_chain_exactness` | Verified |
| `C-10` | §4 | Incremental cycle closure obstruction: closing open chain with edge $h_3$ yields circulation $D_1 h = h_1 + h_2 - h_3 \ne 0$ with dual witness $z = (1, 1, -1)$ certifying $\ell^1$ repair distance $\ge 1$. | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.incremental_cycle_closure_obstruction`) | `test_incremental_cycle_closure_obstruction` | Verified |
| `C-11` | §5 | Boundary-sufficient gluing certifies composable LGGG: under the assumed product identity and local passes, global integration passes with zero defect ($\Delta_E = 0$). | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.boundary_sufficient_gluing_certifies_lggg`) | `test_boundary_sufficient_gluing` | Verified |
| `C-12` | §5 | Boundary insufficiency forces defect: two local passes with divergent global outcomes forces at least one branch to incur $\Delta_E = -1$ (LGGR). | `LEAN4_PROOF` | `lean4/LGGR/Streaming.lean` (`LggrVIII.boundary_insufficiency_forces_defect`) | `test_boundary_insufficiency_forces_defect` | Verified |
| `C-13` | §5 | Empirical measurement of NGD, ZDR, and PGD rates across live OpenRouter agent swarms ($N=8, \mathrm{LPR}=1, \mathrm{GPR}=1, \mathrm{NGD}=0, \mathrm{ZDR}=1, \mathrm{PGD}=0$). | `BENCHMARK_RECEIPT` | `receipts/empirical_ngd_benchmark.json` | `test_empirical_ngd_pgd_rates` | Verified |
| `C-14` | §5 | Tests 1–4 live online discovery receipts and deterministic offline replay verification across multi-agent handoff traces. | `BENCHMARK_RECEIPT` | `receipts/test1_fiber_collision.json`, `receipts/test2_prefix_breach.json`, `receipts/test3_cochain_cycle.json`, `receipts/test4_composable_lggg.json` | `test_online_discovery_replay_tests_1_to_4` | Verified |

### Integration correction (2026-12-15)

C-09/C-10: Lean covers the specified integer chain/triangle, not arbitrary trees; Python covers the simple chain and directed triangle with positive rational weights, and refuses other graphs. C-11 assumes the product identity; the Python helper checks supplied verdicts and a declared boundary flag, not G1–G4. C-12 needs both local passes and divergent global verdicts. C-13 and C-14 are historical receipt replays, not independently authenticated live executions or proof of universal gluing. Test 4 verifies only observed report constancy, not boundary sufficiency or the claimed maximum evaluator defect. The historical `Verified` labels do not constitute a fresh toolchain receipt.

### Lean review of `Streaming.lean`

**Statement** Refinement removes all collisions exactly when metadata separates every conflicting pair. Fixed residual cost increases weakly with weights.

**Holds On (Terms)** All input pairs for the refinement claim. Integer weights ordered coordinatewise for the cost claim.

**Discharges / Extends** C11 requires the product identity. Theorems 13–16 cover a specific hole, repair transport, failure of a left inverse and diameter growth. Theorems 17–21 check scalar, Boolean and pairwise properties. Theorems 22–23 preserve coordinate bounds and compare specified costs.

**Counterexamples / Excluded Scope** Two passes allow either global bit. One bit cannot distinguish three answers in one fiber. Raising the first weight from 1 to 4 changes the cheaper of two equal-circulation candidates, so a fixed cost increment can overstate the optimized increment.

**Lean / Rust / Receipt Pointers** Reviewed from `e81919ddcd494bf57ab7d34e2cae2a6489935c3d`. See [the source](lean4/LGGR/Streaming.lean) and [the archived dependency check](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-097-LGGR-VIII/lean4/CheckAxioms.lean) for 32 named theorems checked with Lean 4.35.0 and warnings treated as errors. New checks include `local_passes_without_gluing`, `refinement_iff_separates`, `one_bit_insufficient`, `fixed_residual_mono`, `fixed_cost_change_can_overstate`, `triangle_minimum`, `integer_radius_monotone`.

<a name="volume-ix"></a>

## Volume IX — Distinction, Composition, and the Cost of Repair

- **Paper ID:** `ANA-098-LGGR-IX`
- **Provenance:** Inherited from [ANA-005-LGGR claim ledger](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/paper_claim_ledger.md) at `5eb6fab6adefea30ec142e2a336baf157911a226`. Original claim IDs are retained to preserve traceability; no status is upgraded.
- **AuthorityEffect:** None.
- **Rule for this ledger:** `prose derivation` means the paper states it as exposition. `existing DER citation` means a derivation file under `dag/derivations/` was opened and the claim is that file's recorded statement. `open` means the item was not settled. No row marks a Lean proof that was not read. No row records a compiler run from this pass or the Volume IX editorial adaptation.

The spine stays [LGGR_MATHEMATICAL_CORE.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_MATHEMATICAL_CORE.md). The ownership map stays [LGGR_ALEPH_INTEGRATION.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_ALEPH_INTEGRATION.md). This ledger does not replace [LGGR_CLAIM_CROSSWALK.tsv](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_CLAIM_CROSSWALK.tsv).

| ID | Claim | Status | Where it stands |
| --- | --- | --- | --- |
| `ANA005-Q` | The eight questions are one tower. Later questions add structure; they are not eight separate foundations. | prose derivation | [Volume IX §1](paper.md#volume-ix-section-1). The core already states the tower. It was not copied in full. |
| `ANA005-COST` | Cost does not follow from distinction. | prose derivation | [Volume IX §2](paper.md#volume-ix-section-2). `joint_least` assigns no cost. `least_distinguishing_not_cheapest` was seen as a declaration and was not read as a proof. |
| `ANA005-NORM` | A norm does not follow from a Boolean evaluator. | prose derivation | [Volume IX §2](paper.md#volume-ix-section-2), pointing at the core and Volume V. Volume V's Lean was not read. |
| `ANA005-DESCENT` | Completion does not imply descent. | prose derivation | [Volume IX §2](paper.md#volume-ix-section-2). The three dyadic declarations were located, not read. The verification receipt still calls the DER-14703 instantiation conditional. |
| `ANA005-LOCAL` | Local green does not establish global correctness. | prose derivation | [Volume IX §2](paper.md#volume-ix-section-2). The chord-square is one witness, not a replacement for the volumes. |
| `ANA005-A` | On the binary chord-square, separate face repairs need not be one global repair. At $(1,0)$ with only the chord editable, the chord flip sends the parity pair to $(0,1)$. | existing DER citation | [DER-342](../../dag/derivations/03_finite_obstruction/der_342_editable_chord_square.md), `local_false_green_iff`. Lean was not read. |
| `ANA005-B` | A feasible global repair can break a face that started flat. | existing DER citation | DER-342, `repair_requires_breaking_flat_face`. Lean was not read. |
| `ANA005-C` | Equal finite repair cost does not yield a common successful edit. The two hidden-chord completions have disjoint successful edits. A report selects a minimum edit only when it separates them. | existing DER citation | [DER-338](../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md): `equal_finite_cost_iff`, `no_common_edit`, `observation_resolves_iff`. Lean was not read. The $248$ unequal-minima count is the former note's split, not a sentence copied from the DER statement. |
| `ANA005-D` | When both hidden completions are feasible, the least worst-case observation cost on the three instruments is the minimum of their prices. On equal unit repair cost, the total is that minimum plus one. | existing DER citation | [DER-339](../../dag/derivations/03_finite_obstruction/der_339_priced_hidden_chord_square.md). Lean was not read. The search was not re-run. |
| `ANA005-PO` | Finite priced observation, including the adaptive Bellman construction, is not rebuilt here. | existing DER citation | [DER-340](../../dag/derivations/03_finite_obstruction/der_340_priced_observation.md) records the calculus and says it contains $99$ checked Lean theorems. Those theorems were not read or counted again. |
| `ANA005-PGO` | `pairs_satisfiable`, `singleton_projections_full`, and `no_global_assignment` state a Boolean constraint triangle: every pair of constraints is satisfiable, and the three together are not. | prose derivation | The three statements were read in [0.4.1.13.9.PairwiseGlobalObstruction.lean](../../fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean). They were not compiled. This row is not a proof receipt. |
| `ANA005-ACT` | Pairwise nonempty intersections of successful-action sets, with empty triple intersection, as an action-selection obstruction. | open | Not added. The constraint triangle above is a different carrier. `council_flip` and the LggrVIII council arithmetic were not adopted as this owner. |
| `ANA005-VI` | Claim-level inventory of Volumes VI–VIII. | open | Manuscript files were located. [LGGR_VERIFICATION_RECEIPT.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_VERIFICATION_RECEIPT.md) still says those claims were not verified. The crosswalk rows stay unresolved. |
| `ANA005-MUSE` | MUSE open obligations in [LGGR_OPEN_QUESTIONS.md](https://github.com/dbccpage/omega_codex/blob/5eb6fab6adefea30ec142e2a336baf157911a226/atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/LGGR_ALEPH/LGGR_OPEN_QUESTIONS.md). | open | No receipt in this pass discharges them. The historical receipt does not either. |
| `ANA005-DER133` | A standalone DER-133 file under `dag/derivations/`. | open | DER-342 names DER-133 as a parent. No matching derivation file was found. The link is unresolved. |
| `ANA005-CRATES` | Historical `omega_engine/crates_rs/omega_epk`, `omega_wdp`, and `omega_category_theory` paths. | open | Unresolved. The confirmed crates are `src/omega_engine/local_green_global_red_lggr`, `src/omega_engine/wdp`, and `src/omega_engine/category_theory`. Presence is not a call-site proof. |

---

## TRC — Two Rules consolidation (2027-01-01)

| ID | Claim | Classification | Owner |
|---|---|---|---|
| TRC-L01 | Unobserved-conflict local green (coverage defect) is distinct from complete-coverage local green with global non-realization (gluing defect) | CORRECTION (scope separation) | this paper Vol V §3; `TwoRulesConsolidation.tr016_hidden_obstruction` |
| TRC-L02 | TR-016 three-status minimum holds only as epistemic coverage reporting; on complete (covering) tables U is empty (TR-018) | CORRECTION | `TwoRulesConsolidation.covering_search_never_unresolved`, `statusOfCoveringSearch` |
| TRC-L03 | Partial coverage prohibits certification | REFUSED / UNRESOLVED (false as stated: independent proof can certify) | TRC-A05 fence |
