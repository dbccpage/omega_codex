# Holonomy, quantization and the expanded action: claim ledger

This companion presents all 69 existing assessments for PDF pages 76–85. It preserves the source assignments and separates the source claim, premises, reason, repair cost and formal scope. The two coefficient assessments now reuse the checked component algebra; the broader universal-action derivation remains open. This is not a certification of final atomic or physical completeness.

[Read the section review](holonomy_quantization_review.md) · [Machine-readable ledger](holonomy_quantization_claims.json)

<a id="holonomy_higgs_analogy"></a>

## holonomy_higgs_analogy

**Source claim:** The Higgs potential is a single-frequency version of the full Beltrami geometry.

Source: p. 76, extracted lines 3–9. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=76) · [Working transcription](source_edition.md#pdf-page-76).

**Assessment:** analogy_not_derivation.

**Reason:** A scalar polynomial on field amplitudes and a differential operator on forms have different domains and types. An analogy supplies no map between them.

**Premises and imports:**

- Standing-wave analogy; unspecified V_T

**Repair cost:** Specify an effective-action reduction and a field/amplitude map; keep the analogy separate from its proof.

**Formal scope:** pending


<a id="holonomy_higgs_projection"></a>

## holonomy_higgs_projection

**Source claim:** Yukawa and Dirac structures are low-resolution substitutes for Beltrami overlaps and intrinsic spin.

Source: p. 76, extracted lines 10–17. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=76) · [Working transcription](source_edition.md#pdf-page-76).

**Assessment:** unsupported_dependency.

**Reason:** The proposed overlaps have a degree defect and the spinor identification is unproved. No coarse-graining map or approximation estimate is supplied.

**Premises and imports:**

- Theorem 39 and Term III

**Repair cost:** Derive a typed reduction with error control; independently audit Theorem 39.

**Formal scope:** pending


<a id="holonomy_scalar_eigenmode"></a>

## holonomy_scalar_eigenmode

**Source claim:** The Higgs is the lowest scalar Beltrami eigenmode on S3.

Source: p. 76, extracted lines 18–22. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=76) · [Working transcription](source_edition.md#pdf-page-76).

**Assessment:** domain_mismatch.

**Reason:** This operator acts on one-forms, not scalar functions. If scalar means a physical spin-zero representation rather than form degree, that representation and its mode must be specified.

**Premises and imports:**

- B=star d on coexact one-forms

**Repair cost:** Define the physical scalar sector and its operator, eigenfunction and couplings.

**Formal scope:** pending


<a id="holonomy_higgs_scale_prediction"></a>

## holonomy_higgs_scale_prediction

**Source claim:** V_T resonates at v=246220 MeV, whose local quadratic approximation is the Higgs quartic and predicts 125 GeV.

Source: p. 76, extracted lines 23–31. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=76) · [Working transcription](source_edition.md#pdf-page-76).

**Assessment:** unsupported_numerical_and_type_claim.

**Reason:** No calculation of the resonance or effective potential appears here. A quartic is not a quadratic Taylor polynomial in the scalar amplitude. In the conventional normalization m_H^2=2 lambda v^2, so v alone does not predict m_H while lambda is free.

**Premises and imports:**

- Unspecified V_T; measured electroweak scale; free mu and lambda

**Repair cost:** Define and compute V_T and its effective scalar action, identifying numerical inputs and the expansion variable. Check later numerical sections independently.

**Formal scope:** pending


<a id="holonomy_contact_orientation"></a>

## holonomy_contact_orientation

**Source claim:** The contact volume gives a global orientation and alpha wedge d alpha is its torsion.

Source: p. 76, extracted lines 32–35. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=76) · [Working transcription](source_edition.md#pdf-page-76).

**Assessment:** partly_conditional.

**Reason:** Nonvanishing alpha wedge (d alpha)^n gives an orientation. Calling alpha wedge d alpha connection torsion needs a chosen tensor identification; it is a volume form only when n=1.

**Premises and imports:**

- Contact alpha on S^(2n+1)

**Repair cost:** Retain the orientation result and separately define the relevant connection and torsion.

**Formal scope:** pending


<a id="holonomy_projected_torsion"></a>

## holonomy_projected_torsion

**Source claim:** Nontrivial fiber holonomy forces D_omega A_Q nonzero and induces projected spacetime torsion.

Source: p. 76, extracted lines 36–44. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=76) · [Working transcription](source_edition.md#pdf-page-76).

**Assessment:** missing_map_and_invalid_holonomy_inference.

**Reason:** A flat connection can have nontrivial holonomy. Moreover D_omega e is a vector-valued two-form while Pi(A_Q) has no stated degree or representation. Curvature and holonomy do not alone define this sum.

**Premises and imports:**

- Unified so(N) connection and undefined projection Pi

**Repair cost:** Specify the embedding, projection, degrees and solder form; prove the result for this actual connection rather than using holonomy alone.

**Formal scope:** pending


<a id="holonomy_chirality_reversal"></a>

## holonomy_chirality_reversal

**Source claim:** Alpha reversal negates its torsion three-form and forces chirality and a time arrow.

Source: p. 76, extracted lines 45; p. 77, extracted lines 3–6; p. 78, extracted lines 13–16. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=76) · [Working transcription](source_edition.md#pdf-page-76).

**Assessment:** repeated_sign_error.

**Reason:** Both alpha and d alpha reverse, so their wedge is unchanged. A conjugate line bundle may negate c1, but this does not negate that three-form or prove physical chirality or time asymmetry.

**Premises and imports:**

- T=alpha wedge d alpha

**Repair cost:** Correct the sign; define the field transformation and a separate dynamical argument. Section 12.4 remains to be audited.

**Formal scope:** pending


<a id="holonomy_charge_conjugation"></a>

## holonomy_charge_conjugation

**Source claim:** Fiber reversal realizes charge conjugation and may not be a bundle symmetry.

Source: p. 77, extracted lines 7–12. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=77) · [Working transcription](source_edition.md#pdf-page-77).

**Assessment:** conditional_character_identity.

**Reason:** Precomposing a character with inversion changes its weight sign. Full spinor charge conjugation also needs the conjugate representation and an antilinear spinor map. Bundle equivalence depends on whether base and group automorphisms are allowed.

**Premises and imports:**

- Integer U(1) character; fixed base and group conventions

**Repair cost:** State the permitted automorphisms and construct the spinor transformation; do not infer a physical symmetry violation from a fixed-base bundle comparison alone.

**Formal scope:** pending


<a id="holonomy_vertical_horizontal_roles"></a>

## holonomy_vertical_horizontal_roles

**Source claim:** Fibers are vertical phase lines while Beltrami potential lines are horizontal.

Source: p. 77, extracted lines 13–21. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=77) · [Working transcription](source_edition.md#pdf-page-77).

**Assessment:** partly_definition_inconsistent_identification.

**Reason:** Vertical versus horizontal is a valid connection distinction. The previously used Reeb Beltrami eigenfield is vertical, so it cannot also establish the claimed horizontal flow.

**Premises and imports:**

- Hopf connection; earlier Reeb Beltrami example

**Repair cost:** Specify a horizontal vector field or base curve and distinguish it from the Reeb field and the operator.

**Formal scope:** pending


<a id="holonomy_twist_rate"></a>

## holonomy_twist_rate

**Source claim:** Every horizontal traversal spirals at a rate fixed by c1; trivial bundles have closing horizontal lifts.

Source: p. 77, extracted lines 22–26. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=77) · [Working transcription](source_edition.md#pdf-page-77).

**Assessment:** topology_does_not_fix_holonomy_rate.

**Reason:** The Chern number fixes a total curvature period, not the holonomy of each loop or a speed. A trivial bundle can carry nonflat connections with nontrivial loop holonomy.

**Premises and imports:**

- Chern class used as local connection data

**Repair cost:** Use a specified connection and path, compute holonomy, and give a temporal parametrization separately.

**Formal scope:** pending


<a id="holonomy_phase_equals_time"></a>

## holonomy_phase_equals_time

**Source claim:** Schrodinger evolution is the Hopf phase action and Wick rotation maps its generator to time.

Source: p. 77, extracted lines 27–30. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=77) · [Working transcription](source_edition.md#pdf-page-77).

**Assessment:** generator_identification_unproved.

**Reason:** Generic Hamiltonians change relative phases and move the projective state; a common phase acts trivially on it. No specified analytic continuation maps a compact periodic fiber to noncompact time.

**Premises and imports:**

- Hamiltonian identified with a scalar phase generator

**Repair cost:** Define the Hamiltonian and continuation, its domain and observables; supply the extra dynamical/time structure.

**Formal scope:** pending


<a id="holonomy_reeb_uniqueness"></a>

## holonomy_reeb_uniqueness

**Source claim:** The Reeb field is the unique globally defined preferred vector field and unique complement to xi.

Source: p. 77, extracted lines 31–34; p. 77, extracted lines 39–43. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=77) · [Working transcription](source_edition.md#pdf-page-77).

**Assessment:** overstated_uniqueness.

**Reason:** The two Reeb equations uniquely determine R for fixed alpha. A complement to ker alpha is not unique: R+X is transverse for every horizontal X. c1 alone does not select alpha, its scale or all these fields.

**Premises and imports:**

- Fixed contact form

**Repair cost:** Restrict uniqueness to the Reeb equations for supplied alpha and distinguish transversality, normalization and naturality requirements.

**Formal scope:** pending


<a id="holonomy_wick_time_arrow"></a>

## holonomy_wick_time_arrow

**Source claim:** A preferred contact orientation must become the temporal direction and arrow under Wick rotation.

Source: p. 77, extracted lines 35–36; p. 78, extracted lines 3–12. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=77) · [Working transcription](source_edition.md#pdf-page-77).

**Assessment:** physical_premises_inserted.

**Reason:** The proof imports a spatial/temporal distinction, parity condition and time orientation rather than deriving them. A screw analogy is not an analytic continuation or an entropy law.

**Premises and imports:**

- Assumed reflection symmetry of spatial directions and orientation of time

**Repair cost:** Specify the Lorentzian continuation and dynamics, and list orientation and thermodynamic assumptions independently.

**Formal scope:** pending


<a id="holonomy_fixed_holonomy"></a>

## holonomy_fixed_holonomy

**Source claim:** Every closed base curve fails to close by 2pi c1=2pi, giving one forward time unit.

Source: p. 77, extracted lines 37–38; p. 78, extracted lines 17–23. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=77) · [Working transcription](source_edition.md#pdf-page-77).

**Assessment:** wrong_loop_period_and_identity_phase.

**Reason:** Curvature integrates to 2pi over a generating closed two-cycle, not every spanning disk. A loop can have arbitrary small holonomy. A 2pi U(1) phase is the identity, so it does not make its horizontal lift fail to close.

**Premises and imports:**

- Hopf bundle c1=1

**Repair cost:** Distinguish total Chern period, loop holonomy and a chosen real lift of phase. Remove the universal rate and temporal conclusion.

**Formal scope:** The existing theorem equates the circle phases at zero and 2*pi. It does not calculate connection holonomy on arbitrary loops, identify time evolution, or derive an arrow of time.

- `GaugeChargePhaseDescent.same_circle_phase`: [source](../../../../lean4/GaugeChargePhaseDescent.lean), [recorded check](phase_descent_lean_receipt.json).

<a id="holonomy_phase_projection_entropy"></a>

## holonomy_phase_projection_entropy

**Source claim:** Discarding the Hopf fiber phase produces a mixed reduced state via a partial trace.

Source: p. 78, extracted lines 24–27. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=78) · [Working transcription](source_edition.md#pdf-page-78).

**Assessment:** quotient_not_tensor_trace.

**Reason:** The Hopf phase quotient identifies a normalized vector with its ray. Its rank-one matrix is unchanged by every global phase and by phase averaging. Partial trace instead requires a Hilbert tensor factorization and an actual state on it.

**Premises and imports:**

- For the checked matrix counterexample: a finite complex vector with unit norm and phases in the actual complex unit circle.
- A physical finite mixture additionally requires nonnegative weights summing to one; the checked affine-average identity only needs their sum to be one.
- A tensor-product decomposition, physical partial-trace map, entropy functional and dynamics must be separately supplied for the broader source claim.

**Repair cost:** Define subsystem, tensor product, state and channel if a partial trace is intended; phase quotient alone preserves purity.

**Formal scope:** Five existing kernel-checked matrix/circle identities show that global phase and finite normalized phase averages preserve the same Hermitian trace-one idempotent. The interpretation as a pure quantum state and the entropy conclusion are written bridges; no continuous partial trace, entropy functional or thermodynamic law is formalized.

- `GaugePhaseInformationLoss.circle_outer_invariant`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.outer_hermitian`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.normalized_outer_idempotent`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.normalized_outer_trace`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.finite_phase_average`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).

<a id="holonomy_topological_entropy_bound"></a>

## holonomy_topological_entropy_bound

**Source claim:** Nonzero c1 forces measurement disturbance, entanglement and a positive entropy lower bound.

Source: p. 78, extracted lines 28–34. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=78) · [Working transcription](source_edition.md#pdf-page-78).

**Assessment:** state_and_channel_missing.

**Reason:** A nontrivial bundle does not specify a density operator, measurement instrument, subsystem factorization or entropy functional. The nontrivial Hopf bundle of normalized pure states maps precisely to pure ray projectors.

**Premises and imports:**

- For the checked matrix counterexample: a finite complex vector with unit norm and phases in the actual complex unit circle.
- A physical finite mixture additionally requires nonnegative weights summing to one; the checked affine-average identity only needs their sum to be one.
- A tensor-product decomposition, physical partial-trace map, entropy functional and dynamics must be separately supplied for the broader source claim.

**Repair cost:** Supply the state family, measurement/channel and entropy definition, then prove a bound with its quantifiers; do not infer it from c1 alone.

**Formal scope:** Five existing kernel-checked matrix/circle identities show that global phase and finite normalized phase averages preserve the same Hermitian trace-one idempotent. The interpretation as a pure quantum state and the entropy conclusion are written bridges; no continuous partial trace, entropy functional or thermodynamic law is formalized.

- `GaugePhaseInformationLoss.circle_outer_invariant`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.outer_hermitian`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.normalized_outer_idempotent`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.normalized_outer_trace`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.finite_phase_average`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).

<a id="holonomy_second_law"></a>

## holonomy_second_law

**Source claim:** Every fiber revolution irreversibly adds entropy, deriving the second law.

Source: p. 78, extracted lines 35–39. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=78) · [Working transcription](source_edition.md#pdf-page-78).

**Assessment:** dynamics_and_monotonicity_missing.

**Reason:** A full phase revolution returns the same ray and density matrix. A monotone entropy law needs specified dynamics, coarse graining and initial-state assumptions; topology alone supplies none.

**Premises and imports:**

- For the checked matrix counterexample: a finite complex vector with unit norm and phases in the actual complex unit circle.
- A physical finite mixture additionally requires nonnegative weights summing to one; the checked affine-average identity only needs their sum to be one.
- A tensor-product decomposition, physical partial-trace map, entropy functional and dynamics must be separately supplied for the broader source claim.

**Repair cost:** Define a physical evolution and entropy, and prove monotonicity under explicit assumptions, including what records phase winding.

**Formal scope:** Five existing kernel-checked matrix/circle identities show that global phase and finite normalized phase averages preserve the same Hermitian trace-one idempotent. The interpretation as a pure quantum state and the entropy conclusion are written bridges; no continuous partial trace, entropy functional or thermodynamic law is formalized.

- `GaugePhaseInformationLoss.circle_outer_invariant`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.outer_hermitian`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.normalized_outer_idempotent`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.normalized_outer_trace`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).
- `GaugePhaseInformationLoss.finite_phase_average`: [source](../../../../lean4/GaugePhaseInformationLoss.lean), [recorded check](phase_information_lean_receipt.json).

<a id="holonomy_effective_curvature"></a>

## holonomy_effective_curvature

**Source claim:** Projecting fiber curvature modifies Einstein equations without matter.

Source: p. 78, extracted lines 40–46. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=78) · [Working transcription](source_edition.md#pdf-page-78).

**Assessment:** undefined_projection.

**Reason:** The map Pi, tensor types, action and effective equation have not been defined; nonzero topology does not determine a local stress tensor.

**Premises and imports:**

- R_eff=R_LC+Pi(F_S1)

**Repair cost:** Derive a reduction with typed curvature maps and calculate the resulting effective action.

**Formal scope:** pending


<a id="holonomy_noncontractible_hopf_loops"></a>

## holonomy_noncontractible_hopf_loops

**Source claim:** Nonzero c1 produces noncontractible cycles with nontrivial phase transport.

Source: p. 79, extracted lines 3–7. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** wrong_topological_explanation.

**Reason:** Both base and total are simply connected for n>=1. Holonomy can occur along contractible loops because curvature is nonzero. The fiber is a circle, but its loops are contractible in the total sphere.

**Premises and imports:**

- Hopf base CP^n or total S^(2n+1), n>=1

**Repair cost:** Identify the path domain and use curvature-dependent holonomy rather than nonexistent base or total pi1 classes.

**Formal scope:** pending


<a id="holonomy_cosmological_fiber_integral"></a>

## holonomy_cosmological_fiber_integral

**Source claim:** The integral of F_S1 over a circle is a topology-fixed cosmological constant.

Source: p. 79, extracted lines 8–13. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** degree_and_reduction_error.

**Reason:** An ordinary two-form pulls back to zero on a one-dimensional circle and cannot give the claimed nonzero scalar integral. Fiber integration of a two-form would instead produce a one-form on the base.

**Premises and imports:**

- Curvature two-form; integration over S1

**Repair cost:** Specify a contraction, measure and effective-action calculation with units. Neither operation is the printed integral.

**Formal scope:** pending


<a id="holonomy_verlinde_novelty"></a>

## holonomy_verlinde_novelty

**Source claim:** The geometric foundation of the Verlinde formula was previously unidentified.

Source: p. 79, extracted lines 14–18. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** overbroad_novelty.

**Reason:** Witten 1989 already gives a geometric Chern-Simons/surgery account, including Hopf-link amplitudes and a derivation of the fusion formula. This does not validate a new generalization to the manuscript action.

**Premises and imports:**

- Historical claim about the literature

**Repair cost:** Narrow the claimed novelty to a precise new theorem and compare it with the existing construction.

**Formal scope:** pending


<a id="holonomy_total_verlinde"></a>

## holonomy_total_verlinde

**Source claim:** Verlinde computes the full interacting theory for every shell and compact gauge group.

Source: p. 79, extracted lines 19–29; p. 81, extracted lines 5–11. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** missing_theory_equivalence.

**Reason:** Sharing a manifold does not equate two actions or their quantizations. The manuscript includes metric-dependent norm terms; no reduction to a pure Chern-Simons theory or equivalent modular category is proved.

**Premises and imports:**

- All fields assigned to the same Hopf shell

**Repair cost:** Specify the quantum theory and prove the reduction or restrict the result to a justified topological sector.

**Formal scope:** pending


<a id="holonomy_compact_group_embedding"></a>

## holonomy_compact_group_embedding

**Source claim:** Every compact Lie group embeds faithfully into some SU(N).

Source: p. 79, extracted lines 30–31. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** conditional_standard_result.

**Reason:** A faithful finite-dimensional unitary representation can be made determinant one by adjoining its inverse determinant. This establishes an embedding, not equality of gauge theories or quantum partition functions.

**Premises and imports:**

- Compact Lie group, not arbitrary compact topological group

**Repair cost:** Retain the embedding lemma with the dimension adjustment and Lie-group hypothesis; separately prove any dynamical use.

**Formal scope:** pending


<a id="holonomy_chern_sign"></a>

## holonomy_chern_sign

**Source claim:** Each Hopf bundle is the tautological circle bundle with c1=1 by definition.

Source: p. 79, extracted lines 32–34. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** normalization_requires_convention.

**Reason:** The usual tautological line has c1=-h for the positive hyperplane generator h. Dualizing or reversing the circle-action convention changes the sign. For n>1 a Chern number also specifies the evaluated two-cycle.

**Premises and imports:**

- Choice of generator and circle-action convention

**Repair cost:** Fix sign and normalization consistently, and name the generator/cycle instead of treating the convention as a physical asymmetry.

**Formal scope:** pending


<a id="holonomy_fiber_linking"></a>

## holonomy_fiber_linking

**Source claim:** Disjoint fibers imply linking number one in every Hopf sphere.

Source: p. 79, extracted lines 35–38. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** invalid_linking_inference.

**Reason:** Disjoint circles need not link even in dimension three. The usual linking number for p- and q-cycles requires p+q=m-1; two circles have that complementary dimension only in S3, not higher Hopf spheres.

**Premises and imports:**

- Two circular fibers in S^(2N-1)

**Repair cost:** Restrict to the S3 Hopf-link calculation or define a different higher-dimensional invariant and prove its relation to c1.

**Formal scope:** pending


<a id="holonomy_twist_is_verlinde"></a>

## holonomy_twist_is_verlinde

**Source claim:** Setting linking number one in a Casimir twist phase yields the Verlinde formula.

Source: p. 79, extracted lines 39–47. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** different_modular_data.

**Reason:** A representation twist phase is not the fusion-coefficient sum. Mutual linking and framing twist also need distinct definitions. Equation (42), not the single exponential, is the familiar fusion formula under its modular assumptions.

**Premises and imports:**

- A level, representation and framing convention

**Repair cost:** Define the category, level, framing, twist and modular S data separately and prove their required identities.

**Formal scope:** pending


<a id="holonomy_su2_modular_matrix"></a>

## holonomy_su2_modular_matrix

**Source claim:** Equation (41) is the SU(2) level-k modular S matrix.

Source: p. 79, extracted lines 48–55. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=79) · [Working transcription](source_edition.md#pdf-page-79).

**Assessment:** conditional_standard_result.

**Reason:** The displayed sine matrix has the conventional SU(2) form. Importing that modular data does not derive it from the proposed torsion action.

**Premises and imports:**

- Nonnegative integer k and half-integer labels 0 through k/2

**Repair cost:** State the representation-theoretic input and retain half-integer indexing explicitly.

**Formal scope:** pending


<a id="holonomy_fusion_coefficients"></a>

## holonomy_fusion_coefficients

**Source claim:** Equation (42) computes SU(2) fusion coefficients.

Source: p. 80, extracted lines 3–9. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=80) · [Working transcription](source_edition.md#pdf-page-80).

**Assessment:** conditional_standard_result.

**Reason:** This is the usual modular fusion expression with conjugation and denominator. The result concerns the specified fusion category, not arbitrary interacting correlation functions.

**Premises and imports:**

- The stated modular S matrix and valid integrable labels

**Repair cost:** Keep the domain and category explicit and prove any equivalence to the proposed physical theory.

**Formal scope:** pending


<a id="holonomy_total_partition_formula"></a>

## holonomy_total_partition_formula

**Source claim:** Equation (43) gives the full partition function with Beltrami multiplicities as exponents.

Source: p. 80, extracted lines 10–22. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=80) · [Working transcription](source_edition.md#pdf-page-80).

**Assessment:** formula_not_derived.

**Reason:** The expression inserts spectral multiplicities into a quantum-dimension-like product without a state-sum or path-integral derivation. Its dependence on genus, manifold, insertions and framing is unspecified.

**Premises and imports:**

- Integrable weights, roots and unexplained m_alpha

**Repair cost:** Define m_alpha, the observable and its quantization, then derive the formula and its specializations.

**Formal scope:** pending


<a id="holonomy_partition_count"></a>

## holonomy_partition_count

**Source claim:** For SU(2) on S3 the partition function is k+1.

Source: p. 80, extracted lines 23–26. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=80) · [Working transcription](source_edition.md#pdf-page-80).

**Assessment:** count_not_partition_function.

**Reason:** There are k+1 such labels; this does not identify a sphere partition function. In standard SU(2) Chern-Simons normalization Z(S3)=sqrt(2/(k+2))*sin(pi/(k+2)), whereas k+1 is the torus state count. At k=1 these are 1/sqrt(2) and 2.

**Premises and imports:**

- Counting half-integer integrable labels

**Repair cost:** Specify the manifold and observable and retain the correct normalization; do not replace a partition function by a label count.

**Formal scope:** pending


<a id="holonomy_unique_physical_tower"></a>

## holonomy_unique_physical_tower

**Source claim:** Electromagnetism forces all gauge structure to be the complex Hopf tower.

Source: p. 80, extracted lines 27–35. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=80) · [Working transcription](source_edition.md#pdf-page-80).

**Assessment:** compatibility_redefined_as_conclusion.

**Reason:** A product U(1) times G gauge theory or an associated bundle can coexist with electromagnetism without having a sphere total bundle. The inference defines compatibility to mean the desired Hopf construction.

**Premises and imports:**

- U(1) electromagnetism and compatibility with other groups

**Repair cost:** State the extra universal-bundle, sphere and reduction hypotheses as inputs and prove the relevant classification without claiming empirical necessity.

**Formal scope:** pending


<a id="holonomy_finite_hilbert"></a>

## holonomy_finite_hilbert

**Source claim:** The quantum Hilbert space of the full shell theory is finite of dimension V(k).

Source: p. 80, extracted lines 36–39. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=80) · [Working transcription](source_edition.md#pdf-page-80).

**Assessment:** not_established.

**Reason:** Compact manifolds can have infinite-dimensional L2 state spaces and infinitely many eigenmodes. A finite integrable-label set in a topological quantization does not truncate the stated field theory.

**Premises and imports:**

- Theorem 34 and a Chern-Simons level

**Repair cost:** Construct the physical Hilbert space with constraints and prove the finite-dimensional reduction.

**Formal scope:** pending


<a id="holonomy_metric_independence"></a>

## holonomy_metric_independence

**Source claim:** The full action is topological and its closed-manifold partition function equals Hilbert dimension.

Source: p. 80, extracted lines 40–42. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=80) · [Working transcription](source_edition.md#pdf-page-80).

**Assessment:** wrong_scope_and_trace_identity.

**Reason:** The star-dependent kinetic terms depend on the metric. Even a topological theory relates dimension to a trace on a product Sigma times S1, not every closed manifold partition function.

**Premises and imports:**

- Norm terms with a Hodge star; arbitrary closed shell

**Repair cost:** Prove metric independence or remove it, specify the boundary/time decomposition and use the correct trace or gluing relation.

**Formal scope:** pending


<a id="holonomy_level_quantization"></a>

## holonomy_level_quantization

**Source claim:** Compactness quantizes k to a nonnegative integer and ensures finite dimension.

Source: p. 80, extracted lines 43–45. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=80) · [Working transcription](source_edition.md#pdf-page-80).

**Assessment:** wrong_source_of_quantization.

**Reason:** Chern-Simons level quantization comes from the transformation of the exponentiated action under large gauge transformations with a chosen normalization. Compactness alone gives no such law; nonnegativity is an additional convention/unitarity choice.

**Premises and imports:**

- A compact shell

**Repair cost:** Define the action, gauge group/global form and normalization and derive its admissible levels.

**Formal scope:** pending


<a id="holonomy_exact_solvability"></a>

## holonomy_exact_solvability

**Source claim:** Each of the spectral theorem, Verlinde formula and algebraic torsion equation solves every interacting field exactly.

Source: p. 80, extracted lines 46–55; p. 81, extracted lines 3–4. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=80) · [Working transcription](source_edition.md#pdf-page-80).

**Assessment:** unsupported_solvability_inference.

**Reason:** A spectral theorem does not compute an unknown spectrum or all interacting correlators. Fusion data do not solve arbitrary matter dynamics; the purported algebraic gravity equation was not derived.

**Premises and imports:**

- Three allegedly independent mechanisms

**Repair cost:** Specify the observables and provide constructive calculations or a proven equivalence for each claimed solution.

**Formal scope:** pending


<a id="holonomy_sm_equivalence"></a>

## holonomy_sm_equivalence

**Source claim:** The expanded action contains every Standard Model term with identical structure.

Source: p. 81, extracted lines 12–17; p. 81, extracted lines 23–24; p. 82, extracted lines 19–23. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=81) · [Working transcription](source_edition.md#pdf-page-81).

**Assessment:** unproved_equivalence.

**Reason:** Identifying names and displaying target vertices does not supply a field redefinition preserving kinetic terms, representations, constraints and interactions. Several claimed input derivations already fail.

**Premises and imports:**

- Standard Physical Identifications; claimed universal action

**Repair cost:** Construct a term-by-term dictionary and derive every coefficient, with assumptions and residual differences recorded.

**Formal scope:** pending


<a id="holonomy_no_free_parameters"></a>

## holonomy_no_free_parameters

**Source claim:** Only the scale v=246220 MeV is a free input.

Source: p. 81, extracted lines 18–19. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=81) · [Working transcription](source_edition.md#pdf-page-81).

**Assessment:** input_accounting_incomplete.

**Reason:** These pages do not derive all normalization choices, the level k, field assignments or perturbation V_T. A units convention is distinct from fixing a dimensionless physical coupling.

**Premises and imports:**

- Relative pairings, level, shell choice and physical identifications

**Repair cost:** List every continuous/discrete input and identify the theorem or measurement fixing it; audit Part III values independently.

**Formal scope:** pending


<a id="holonomy_sm_enhancements"></a>

## holonomy_sm_enhancements

**Source claim:** The theory additionally derives gravity, extra gauge sectors, replacement masses and theta=0.

Source: p. 81, extracted lines 20–22. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=81) · [Working transcription](source_edition.md#pdf-page-81).

**Assessment:** unsupported_dependencies.

**Reason:** The new claims inherit distinct missing derivations; none follows from merely adding their symbols to a Lagrangian.

**Premises and imports:**

- Earlier action and topology arguments

**Repair cost:** Resolve each action, field and topology obligation independently; do not use this summary as new evidence.

**Formal scope:** pending


<a id="holonomy_sm_gauge_groups"></a>

## holonomy_sm_gauge_groups

**Source claim:** The shell hierarchy derives the Standard Model gauge groups.

Source: p. 81, extracted lines 25–27. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=81) · [Working transcription](source_edition.md#pdf-page-81).

**Assessment:** unsupported_identification.

**Reason:** A sphere isometry or transitive action does not by itself select an internal gauge group and its matter representations. Earlier embedding/non-splitting arguments remain defective.

**Premises and imports:**

- Theorems 13,14,20 and Corollary 5

**Repair cost:** Give the principal bundles, group embeddings and reduction/selection rule with their imported assumptions.

**Formal scope:** pending


<a id="holonomy_sm_kinetic"></a>

## holonomy_sm_kinetic

**Source claim:** The Yang-Mills shell expansion gives exactly the SM kinetic/self-interaction terms.

Source: p. 81, extracted lines 28–33. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=81) · [Working transcription](source_edition.md#pdf-page-81).

**Assessment:** conditional_form_not_derivation.

**Reason:** Given suitable independent gauge algebras and pairings the familiar expansion follows, but those choices and the abelian pairing have not been fixed by the argument. The displayed full action also omits a Maxwell cross derivative.

**Premises and imports:**

- Theorem 28 and Killing orthogonality

**Repair cost:** Bind the algebra and pairing, and verify the expanded action including gauge-fixing conventions.

**Formal scope:** pending


<a id="holonomy_sm_mixing_mass"></a>

## holonomy_sm_mixing_mass

**Source claim:** Cartan mixing and torsion give SM vector masses and an annihilated photon generator.

Source: p. 81, extracted lines 34–38. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=81) · [Working transcription](source_edition.md#pdf-page-81).

**Assessment:** stronger_kernel_claim_unproved.

**Reason:** Earlier text only gave a zero diagonal expectation; annihilating a state is stronger. The mass matrix and physical field identification remain undefined.

**Premises and imports:**

- Previous mixing and zero-mode arguments

**Repair cost:** Define V_T and prove its kernel and mass-eigenvector statements rather than upgrading an expectation to an operator identity.

**Formal scope:** pending


<a id="holonomy_sm_fermion_vertices"></a>

## holonomy_sm_fermion_vertices

**Source claim:** The overlaps supply Dirac matrices and chirality projector (1+gamma5).

Source: p. 81, extracted lines 39–43. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=81) · [Working transcription](source_edition.md#pdf-page-81).

**Assessment:** typing_and_normalization_gaps.

**Reason:** The source overlap is a four-form on a three-manifold and the orientation sign is wrong. For gamma5 squared=1, (1+gamma5)/2 is a projector; (1+gamma5) alone is twice it.

**Premises and imports:**

- Theorem 39 and alpha reversal

**Repair cost:** Repair the overlap, spinor representation and chirality derivation; account consistently for the factor two in coefficients.

**Formal scope:** pending


<a id="holonomy_sm_fermion_operator"></a>

## holonomy_sm_fermion_operator

**Source claim:** A form Beltrami bilinear simultaneously replaces the Dirac kinetic and fermion mass terms.

Source: p. 81, extracted lines 44–45; p. 82, extracted lines 3–4. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=81) · [Working transcription](source_edition.md#pdf-page-81).

**Assessment:** operator_equivalence_missing.

**Reason:** The bundles, principal symbols, Clifford action, time derivative and fermion statistics must agree under an explicit map; Peter-Weyl labels alone do not establish this.

**Premises and imports:**

- Identification of form modes with spinors

**Repair cost:** Construct the spinor/form map and show it intertwines the physical Dirac operator, mass term and inner product.

**Formal scope:** pending


<a id="holonomy_sm_higgs_vertices"></a>

## holonomy_sm_higgs_vertices

**Source claim:** Every Higgs interaction, including quartic terms, comes from Term III overlaps.

Source: p. 82, extracted lines 5–8. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** interaction_order_not_derived.

**Reason:** The stated Term III expansion is at most quadratic in connection coefficients, while the target includes cubic and quartic interactions. A nonlinear field map or integrating out fields could change orders, but neither is supplied.

**Premises and imports:**

- Higgs identified as a mode; quadratic connection-curvature expansion

**Repair cost:** Define that map or reduction and compute each interaction instead of assigning existing SM vertices to an overlap.

**Formal scope:** pending


<a id="holonomy_sm_flavor"></a>

## holonomy_sm_flavor

**Source claim:** Cohomology overlaps give CKM/PMNS and fiber phases give CP violation.

Source: p. 82, extracted lines 9–11. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** deferred_quantitative_claim.

**Reason:** The actual matrices, normalization, phases and observables are not derived on these pages; later calculations must be checked independently.

**Premises and imports:**

- Theorems 60-62

**Repair cost:** Audit the cited theorems and preserve all fitted or measured inputs.

**Formal scope:** pending


<a id="holonomy_sm_gravity"></a>

## holonomy_sm_gravity

**Source claim:** Theorem 32 supplies Einstein-Cartan from Term I.

Source: p. 82, extracted lines 12–13. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** repeated_invalid_dependency.

**Reason:** The cited proof replaces D star T with DT, mismatches form degrees and treats Bianchi as a field equation. This summary does not repair it.

**Premises and imports:**

- Earlier gravity derivation

**Repair cost:** Reconstruct the actual gravity action and variation with all independent variables.

**Formal scope:** pending


<a id="holonomy_strong_cp"></a>

## holonomy_strong_cp

**Source claim:** A U(1) structure group has c2=0, so the color Pontryagin term vanishes and theta=0.

Source: p. 82, extracted lines 14–18. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** wrong_bundle_and_characteristic_class.

**Reason:** c2 of a line bundle vanishes, but its F wedge F can represent c1 squared. Neither statement constrains the second characteristic class or theta parameter of a separately introduced color bundle.

**Premises and imports:**

- Line-bundle c2 and separate SU(3) color curvature

**Repair cost:** Define the actual color bundle, topological sectors and quantum phases; prove any relation rather than importing the line-bundle identity.

**Formal scope:** pending


<a id="holonomy_no_gauge_fixing"></a>

## holonomy_no_gauge_fixing

**Source claim:** Compact total geometry removes the need for gauge fixing and ghosts.

Source: p. 82, extracted lines 23–28. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** gauge_redundancy_not_removed.

**Reason:** A compact base still admits infinitely many gauge transformations. Compactness does not by itself construct a gauge-invariant quantization or remove redundant connection variables.

**Premises and imports:**

- Compact shell and geometric replacements

**Repair cost:** Specify a reduced-variable or other consistent quantization; state when gauge fixing or ghost variables are used, rather than claiming compactness eliminates the issue.

**Formal scope:** pending


<a id="holonomy_coefficient_promise"></a>

## holonomy_coefficient_promise

**Source claim:** Part III numerically evaluates every coefficient.

Source: p. 82, extracted lines 29–30. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** deferred_validation_obligation.

**Reason:** No coefficient is certified by this forward reference. Each claimed prediction requires an explicit input/output and uncertainty account.

**Premises and imports:**

- Future calculations

**Repair cost:** Track each mass, coupling, mixing angle and constant to its later computation and measurements.

**Formal scope:** pending


<a id="holonomy_all_shell_connection"></a>

## holonomy_all_shell_connection

**Source claim:** Every Hopf shell has A=cos^2(theta)dphi and F=-sin(2theta)dtheta wedge dphi.

Source: p. 82, extracted lines 31–37. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** rank_deficient_if_full_curvature.

**Reason:** This is a possible local CP1 potential after conventions, not a full connection on every higher shell. A decomposable two-form has F wedge F=0, whereas the Hopf curvature on CP^n must have nonzero top power for n>=2. A principal connection also needs its vertical component.

**Premises and imports:**

- The same two-coordinate formula used for every n

**Repair cost:** Mark this as a restricted chart/slice or give the full multicoordinate connection and transitions; verify contact nondegeneracy.

**Formal scope:** pending


<a id="holonomy_spin10_sphere_action"></a>

## holonomy_spin10_sphere_action

**Source claim:** Spin(10) acts transitively on S9 and the displayed homogeneous quotient describes it.

Source: p. 82, extracted lines 38–45; p. 83, extracted lines 39–40. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** conditional_standard_result_with_bundle_gap.

**Reason:** The round-sphere transitive action and stabilizer Spin(9) are appropriate. General SO(10) rotations do not preserve the chosen complex Hopf fibers: preserving their vertical distribution requires QJ=+/-JQ.

**Premises and imports:**

- Round S9 and the covering of SO(10)

**Repair cost:** Separate round isometries from Hopf-bundle automorphisms and prove the action on the actual connection/contact structure.

**Formal scope:** pending


<a id="holonomy_fifth_shell_selection"></a>

## holonomy_fifth_shell_selection

**Source claim:** S9 is the minimum shell capable of the required gauge, spin and time structures.

Source: p. 82, extracted lines 46–48; p. 83, extracted lines 3–11; p. 84, extracted lines 18–21. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=82) · [Working transcription](source_edition.md#pdf-page-82).

**Assessment:** selection_not_proved.

**Reason:** Lower spheres have spin structures and their symmetry algebras satisfy Jacobi. A preferred 16-component unification representation is an extra representation requirement, not absence of spin or consistent brackets at lower dimensions.

**Premises and imports:**

- Dimensional capacity and chosen Spin(10) construction

**Repair cost:** State the exact allowed representations and selection criteria, then prove minimality within that class; avoid inferring physical time from coordinate count.

**Formal scope:** pending


<a id="holonomy_complex_time_coordinates"></a>

## holonomy_complex_time_coordinates

**Source claim:** The displayed CP4 coordinates and phase operator produce Lorentzian reduction and transcausal dynamics.

Source: p. 83, extracted lines 12–19. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=83) · [Working transcription](source_edition.md#pdf-page-83).

**Assessment:** undefined_dynamical_maps.

**Reason:** Homogeneous coordinates are only defined up to nonzero complex scale; fixing a final phase coordinate needs a chart. No Lorentzian metric reduction, curvature-to-torsion map or evolution law is supplied.

**Premises and imports:**

- Projective coordinates, T proportional to F and a phase ansatz

**Repair cost:** Define charts, independent variables, metric signature, tensor maps and dynamics, then prove the stated causal and propagation properties.

**Formal scope:** pending


<a id="holonomy_sphere_isometries"></a>

## holonomy_sphere_isometries

**Source claim:** The round sphere has isometry group O(n+1), oriented subgroup SO(n+1), and homogeneous stabilizer SO(n).

Source: p. 83, extracted lines 20–31. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=83) · [Working transcription](source_edition.md#pdf-page-83).

**Assessment:** conditional_standard_result.

**Reason:** These are round-sphere results. Choosing the round metric is itself data; the result does not identify the full isometry group with the physical internal gauge group.

**Premises and imports:**

- Round metric supplied

**Repair cost:** Retain the geometry with its metric assumption and separately define the gauge reduction.

**Formal scope:** pending


<a id="holonomy_spin_bundle"></a>

## holonomy_spin_bundle

**Source claim:** The spinor bundle is induced from the isometry-group double cover, requiring no extra field data.

Source: p. 83, extracted lines 32–38. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=83) · [Working transcription](source_edition.md#pdf-page-83).

**Assessment:** partly_conditional.

**Reason:** The homogeneous spin bundle uses the stabilizer Spin(n), whose representation builds the spinor fiber, not simply an arbitrary Spin(n+1) representation. The double cover is universal for n+1>=3, not for SO(2). Its existence does not determine fermion dynamics.

**Premises and imports:**

- Homogeneous round sphere; spin cover

**Repair cost:** Specify the principal spin structure, isotropy representation and associated bundle, and separately the physical spinor action.

**Formal scope:** pending


<a id="holonomy_spin10_generation"></a>

## holonomy_spin10_generation

**Source claim:** A Spin(10) 16 represents one chiral generation and proves the shell is minimal.

Source: p. 83, extracted lines 41–47. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=83) · [Working transcription](source_edition.md#pdf-page-83).

**Assessment:** representation_input_not_shell_derivation.

**Reason:** A 16-component chiral Spin(10) representation is standard unification data with suitable embedding. Identifying that internal representation with spinors of S9 and proving minimality/anomaly cancellation require separate statements; the text does not supply them.

**Premises and imports:**

- Specified subgroup embedding and chiral spin representation

**Repair cost:** Give branching, global group quotients, physical chirality and anomaly calculations, and a precise minimality criterion.

**Formal scope:** pending


<a id="holonomy_killing_algebra"></a>

## holonomy_killing_algebra

**Source claim:** Gauge algebras are exactly shell Killing algebras and closure follows from Jacobi.

Source: p. 84, extracted lines 3–9. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=84) · [Working transcription](source_edition.md#pdf-page-84).

**Assessment:** algebras_not_identical.

**Reason:** The full Killing algebras of round S3 and S5 are so(4) of dimension 6 and so(6) of dimension 15, not su(2) of dimension 3 and su(3) of dimension 8. A subalgebra can act, but must be selected. Jacobi does not by itself ensure an arbitrary chosen span closes.

**Premises and imports:**

- Chosen round metric and gauge identification

**Repair cost:** Specify the selected Lie subalgebra and prove bracket closure and its physical role.

**Formal scope:** pending


<a id="holonomy_gauge_self_interactions"></a>

## holonomy_gauge_self_interactions

**Source claim:** Shell curvature forces all non-Abelian self-interactions and absence of photon-photon vertices.

Source: p. 84, extracted lines 10–17. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=84) · [Working transcription](source_edition.md#pdf-page-84).

**Assessment:** conditional_classical_statement.

**Reason:** Non-Abelian brackets yield classical cubic/quartic Yang-Mills terms once the action is chosen. An Abelian Maxwell action has no such bare vertices, but matter-mediated quantum photon scattering is not ruled out. Base curvature is not the gauge bracket.

**Premises and imports:**

- A Yang-Mills action and gauge brackets

**Repair cost:** Distinguish base curvature, gauge curvature, action choice and classical versus effective quantum interactions.

**Formal scope:** pending


<a id="holonomy_expanded_gauge_kinetics"></a>

## holonomy_expanded_gauge_kinetics

**Source claim:** The first lines of (45) are the ungauge-fixed vector kinetic and mass terms.

Source: p. 85, extracted lines 3–7. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** missing_kinetic_cross_term.

**Reason:** Expanding -1/4 F_mu_nu F^mu_nu gives -1/2 partial_mu A_nu partial^mu A^nu plus +1/2 partial_mu A_nu partial^nu A^mu. The latter is absent. A periodic pure gradient has F=0 but a nonzero integral of the printed term.

**Premises and imports:**

- A fixed comparison with the ungauge-fixed curvature density -F squared / 4.
- The stated Abelian pure-gradient realization and periodic boundary conditions for the written integral counterexample.

**Repair cost:** Restore the full kinetic term or specify and derive the gauge-fixed formulation with its constraints and quantization.

**Formal scope:** The existing Lean theorem supplies a symmetric derivative table with zero Abelian curvature and nonzero derivative-square contraction. The global periodic pure-gradient realization and nonzero action integral are written evidence, not a formalized field-theory variation.

- `GaugeActionFoundationChecks.derivative_square_not_maxwell`: [source](../../../../lean4/GaugeActionFoundationChecks.lean), [recorded check](action_foundation_lean_receipt.json).

<a id="holonomy_expanded_cubic_vertices"></a>

## holonomy_expanded_cubic_vertices

**Source claim:** The displayed ZWW and AWW cubic vertices follow from the universal action.

Source: p. 85, extracted lines 8–15. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** component_match_universal_derivation_open.

**Reason:** Both p.85 cubic groups reproduce the p.60 ZWW/AWW expressions exactly after whitespace normalization. The existing component proof gives their -i*g*cw and -i*g*sw coefficients under the declared charged-field convention. This establishes the local comparison, not their derivation from the proposed shell action.

**Premises and imports:**

- A declared real classical SU(2) gauge field and invariant pairing with density -F squared / 4.
- W+=(a-i b)/sqrt(2), W-=(a+i b)/sqrt(2), and N=sw*A+cw*Z, with fixed index and conjugation conventions.
- A separate physical field map and reduction are needed to identify this conventional comparison with the proposed universal action.

**Repair cost:** Retain both displayed coefficients. Supply the physical reduction and normalized field map from the proposed action, calculate the couplings independently, and restore or justify the separately missing quadratic kinetic cross term.

**Formal scope:** Existing kernel-checked component algebra applies to the repeated display. The gauge-bundle reduction, physical field identification, numerical couplings and quantization remain unproved by these declarations.

- `GaugeActionInteractionChecks.charged_pair_normalization`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).
- `GaugeActionInteractionChecks.weak_cubic_pair`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).
- `GaugeActionInteractionChecks.symmetrized_contraction`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).
- `GaugeActionInteractionChecks.cubic_neutral_linear`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).

<a id="holonomy_expanded_quartic_vertices"></a>

## holonomy_expanded_quartic_vertices

**Source claim:** The displayed W, Z and photon quartic vertices follow from the universal action.

Source: p. 85, extracted lines 16–19. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** component_match_universal_derivation_open.

**Reason:** The four p.85 quartic groups repeat the checked p.60 expressions; the only non-whitespace extraction difference is the earlier equation label (17). The four-W, ZZWW, AAWW and AZWW coefficients, including the mixed Hermitian-conjugate contribution, match the normalized curvature-square expansion. The proposed universal-action derivation remains open.

**Premises and imports:**

- A declared real classical SU(2) gauge field and invariant pairing with density -F squared / 4.
- W+=(a-i b)/sqrt(2), W-=(a+i b)/sqrt(2), and N=sw*A+cw*Z, with fixed index and conjugation conventions.
- A separate physical field map and reduction are needed to identify this conventional comparison with the proposed universal action.

**Repair cost:** Retain all four coefficients and the Hermitian-conjugate term with the stated reality conventions. Prove the actual reduction and field normalization from the proposed action; the matching conventional polynomial does not determine the numerical couplings.

**Formal scope:** Existing kernel-checked ordered-pair algebra and finite-index symmetrization apply to this repeated polynomial. Full geometric realization and derivation of the physical model remain separate.

- `GaugeActionInteractionChecks.four_w_pair`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).
- `GaugeActionInteractionChecks.neutral_four_pair`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).
- `GaugeActionInteractionChecks.neutral_quartic_mixing`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).
- `GaugeActionInteractionChecks.charged_pair_conjugation`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).
- `GaugeActionInteractionChecks.symmetrized_contraction`: [source](../../../../lean4/GaugeActionInteractionChecks.lean), [recorded check](action_interaction_lean_receipt.json).

<a id="holonomy_expanded_beltrami_bilinears"></a>

## holonomy_expanded_beltrami_bilinears

**Source claim:** Shell-restricted Beltrami bilinears supply all fermion and scalar kinetic/mass terms.

Source: p. 85, extracted lines 20–38. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** common_density_map_missing.

**Reason:** Bilinears on several manifolds are added to a four-dimensional density without integration/reduction maps, units or a common spinor/scalar identification. Dimension-dependent star d conventions also matter.

**Premises and imports:**

- Different-degree forms on different spheres

**Repair cost:** Define each reduction, measure and physical field map; prove the common four-dimensional action and avoid double counting.

**Formal scope:** pending


<a id="holonomy_expanded_color_em_currents"></a>

## holonomy_expanded_color_em_currents

**Source claim:** The color and electromagnetic current terms are derived with the listed charges.

Source: p. 85, extracted lines 39–42. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** input_or_unproved_coefficient.

**Reason:** The charges and representation matrices appear as conventional target data. The preceding construction has not independently selected these normalized values.

**Premises and imports:**

- Quark/lepton representations and charge normalization

**Repair cost:** Trace each representation and charge to a theorem or explicit input, then verify the coupling convention and normalization.

**Formal scope:** pending


<a id="holonomy_expanded_neutral_quark_current"></a>

## holonomy_expanded_neutral_quark_current

**Source claim:** The displayed neutral quark current is identical to the Standard Model one.

Source: p. 85, extracted lines 43–44. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** relative_isospin_mismatch.

**Reason:** The neutrino/electron terms fix the displayed normalized pattern 2T3(1+gamma5)-4Q sin^2(thetaW). It predicts u: 1+gamma5-(8/3)s^2 and d: -1-gamma5+(4/3)s^2. The printed u has -1+gamma5+(4/3)s^2 and d has +1+gamma5-(2/3)s^2; both axial signs are positive despite opposite doublet T3.

**Premises and imports:**

- The displayed lepton and charged-current conventions, with common prefactor i*g/(4*cw).
- Weak-doublet assignments (T3,Q)=(1/2,2/3),(-1/2,-1/3), and a common nonzero axial convention.

**Repair cost:** Derive all neutral currents from the same T3 and Q matrices as the charged and electromagnetic currents; fix the relative coefficients, not only a global sign.

**Formal scope:** The existing Lean theorems check the vector/axial coefficient comparison and the impossibility of repairing opposite weak-isospin signs by one common nonzero axial convention. They do not formalize the complete Standard Model.

- `GaugeActionFoundationChecks.neutral_lepton_convention`: [source](../../../../lean4/GaugeActionFoundationChecks.lean), [recorded check](action_foundation_lean_receipt.json).
- `GaugeActionFoundationChecks.neutral_quark_coefficients`: [source](../../../../lean4/GaugeActionFoundationChecks.lean), [recorded check](action_foundation_lean_receipt.json).
- `GaugeActionFoundationChecks.printed_down_current_ne`: [source](../../../../lean4/GaugeActionFoundationChecks.lean), [recorded check](action_foundation_lean_receipt.json).
- `GaugeActionFoundationChecks.common_axial_convention_cannot_repair`: [source](../../../../lean4/GaugeActionFoundationChecks.lean), [recorded check](action_foundation_lean_receipt.json).

<a id="holonomy_expanded_charged_currents"></a>

## holonomy_expanded_charged_currents

**Source claim:** The W charged-current terms with mixing matrices have the required structure.

Source: p. 85, extracted lines 45–46. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** conditional_structure_unverified_mixing.

**Reason:** The written pair resembles hermitian-conjugate charged currents in a chosen gamma5 convention. The flavor matrices and their derivation have not been checked, and must be consistent with the neutral-current repair.

**Premises and imports:**

- Common chirality and unitary flavor matrices

**Repair cost:** Verify conjugation, normalization, flavor unitarity and the exact derivation of the matrices.

**Formal scope:** pending


<a id="holonomy_expanded_higgs_gauge"></a>

## holonomy_expanded_higgs_gauge

**Source claim:** The displayed HWW, HZZ and quartic Higgs-gauge coefficients come from Term III.

Source: p. 85, extracted lines 47–48. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** derivation_missing.

**Reason:** These coefficients are not calculated by the previously displayed linear/quadratic contact expansion. A consistent field map and source action remain required.

**Premises and imports:**

- Conventional masses and couplings inserted

**Repair cost:** Derive both cubic and quartic coefficients and their mass/coupling relations from the actual scalar sector.

**Formal scope:** pending


<a id="holonomy_expanded_higgs_self_yukawa"></a>

## holonomy_expanded_higgs_self_yukawa

**Source claim:** Higgs cubic/quartic and fermion-Higgs terms replace the scalar potential and Yukawa couplings.

Source: p. 85, extracted lines 49–52. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** replacement_not_shown.

**Reason:** The printed expression explicitly contains H cubed, H fourth power and mass-dependent fermion-Higgs couplings. Renaming their origin does not show the scalar potential/Yukawa structure is absent or derived.

**Premises and imports:**

- H, M_H, M_W and fermion masses

**Repair cost:** Supply their calculation and clarify which conventional structures are reproduced, which independent parameters are removed, and which physical inputs remain.

**Formal scope:** pending


<a id="holonomy_expanded_gravity_higher_shells"></a>

## holonomy_expanded_gravity_higher_shells

**Source claim:** Einstein-Hilbert plus cosmological and SU(4)/SU(5) kinetic terms are derived additions.

Source: p. 85, extracted lines 53–54. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** unsupported_added_terms.

**Reason:** The failed torsion variation has not produced the printed Einstein-Hilbert term. The higher-sector fields still need a shared spacetime interpretation and normalization.

**Premises and imports:**

- Theorem 32 and shell reductions

**Repair cost:** Derive these terms in a common effective action, preserving any genuinely imported gravity or gauge terms as assumptions.

**Formal scope:** pending


<a id="holonomy_expanded_variation"></a>

## holonomy_expanded_variation

**Source claim:** A single variation delta S/delta A=0 governs the entire displayed action.

Source: p. 85, extracted lines 55. [Original PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=85) · [Working transcription](source_edition.md#pdf-page-85).

**Assessment:** variational_variable_map_missing.

**Reason:** The display contains spinors, H, metric and several gauge fields. Without explicit functions of A or constraints, varying only A does not yield their separate equations.

**Premises and imports:**

- A as the only independent variable

**Repair cost:** State independent fields or their differentiable maps from A and derive the full constrained variation.

**Formal scope:** pending
