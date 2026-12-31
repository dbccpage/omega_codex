# Neutrino, massless-sector and magnetic-moment claim ledger

Provisional assessments of PDF pp.136-145. All substantive extracted fragments are assigned, but semantic atomic completeness and full formalization remain open. Read neutrino_massless_pending_review.md for the connected argument and primary references.

## neutrino_hodge_degree

**Source:** PDF 136:3-7; editor LF 6635:1.

**Assertion:** The Hodge star identifies two-forms with one-forms on S3.

**Premises:** Fixed oriented Riemannian metric.

**Assessment — standard_geometric_import:** The degree identification is standard; it does not select the physical field or its operator domain.

**Repair and cost:** State the metric, orientation and tensor-valued extension.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_coexact_reduction

**Source:** PDF 136:4-7; editor LF 6636:1.

**Assertion:** The torsion two-form therefore becomes a coexact one-form.

**Premises:** Differential constraints on torsion.

**Assessment — missing_differential_hypothesis:** A degree-changing isomorphism alone does not make its image coexact. Closure or the relevant Hodge projection must be justified.

**Repair and cost:** Derive the differential constraint and remove harmonic modes with stated hypotheses.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s3_action

**Source:** PDF 136:5-7; editor LF 6637:1.

**Assertion:** The reduced torsion enters a Chern-Simons action with star-d on one-forms.

**Premises:** Field identification and variational action.

**Assessment — supplied_action:** Correct form degrees do not derive this action from the earlier torsion field.

**Repair and cost:** Specify the field map and vary the proposed action.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s5_action

**Source:** PDF 136:7-10; editor LF 6639:1.

**Assertion:** The S5 torsion enters the global two-form action integral C wedge dC.

**Premises:** Global real two-form on a closed S5.

**Assessment — vanishing_action_obstruction:** The preceding review shows this quadratic global action vanishes by Leibniz and Stokes.

**Repair and cost:** Change or justify field content, patching and pairing; derive the resulting action.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_middle_degree

**Source:** PDF 136:11-12; editor LF 6643:1.

**Assertion:** Star-d preserves p-form degree when the dimension is 2p+1.

**Premises:** Metric Hodge star.

**Assessment — correct_degree_count:** Exterior differentiation raises the degree once and Hodge star complements it. This does not establish self-adjointness or positivity.

**Repair and cost:** Retain the degree count and supply the operator convention and domain.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s9_degree

**Source:** PDF 136:13-15; editor LF 6645:1.

**Assertion:** The two-form Chern-Simons expression is not a top-degree action on S9.

**Premises:** C wedge dC without extra factors.

**Assessment — correct_restricted_obstruction:** The expression has degree five. This excludes that expression on S9 but not every possible action.

**Repair and cost:** Limit the exclusion to the displayed field and expression.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_norm_choice

**Source:** PDF 136:14-19; editor LF 6646:1.

**Assertion:** The torsion must therefore use the displayed squared L2 norm.

**Premises:** Action-selection principle.

**Assessment — unproved_exhaustiveness:** Excluding one action does not select a unique quadratic or interacting functional.

**Repair and cost:** Supply an action-selection principle and admissible alternatives.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_norm_hessian

**Source:** PDF 136:16-20; editor LF 6648:1.

**Assertion:** The Hessian of gamma9 times the squared L2 norm of T is Delta2.

**Premises:** T is the independent variational field; fixed metric.

**Assessment — false_for_stated_variable:** Its Hessian is twice gamma9 times the Hilbert pairing, hence the identity relative to that pairing, not the Laplacian.

**Repair and cost:** Specify derivative-dependent fields and apply the chain rule, or replace the claimed Hessian.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.norm_squared_hessian, GaugeNeutrinoModeObstructions.norm_squared_hessian_apply.

## neutrino_lower_framing

**Source:** PDF 136:21-26; editor LF 6653:1.

**Assertion:** The lower-shell framing six follows from the maximal generational orbit and its self-linking.

**Premises:** Earlier framing and generation arguments.

**Assessment — unproved_normalization_transfer:** The earlier self-linking and determinant normalization gaps remain. Their repetition does not derive six.

**Repair and cost:** Derive the chosen framing from a defined determinant and orbit convention.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_fermionic_norm

**Source:** PDF 136:27-29; editor LF 6659:1.

**Assertion:** An L2 rather than Chern-Simons action gives a fermionic determinant with exponent positive one-half.

**Premises:** Field statistics and functional integration measure.

**Assessment — false_implication:** Action shape does not determine commuting versus Grassmann statistics or determinant versus Pfaffian power.

**Repair and cost:** Specify the statistics, bilinear operator and measure before evaluating the integral.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_spin_framing_rule

**Source:** PDF 136:30-32; editor LF 6662:1.

**Assertion:** Fermionic determinant framing equals the number of independent spinor components.

**Premises:** A rule distributing a determinant across components.

**Assessment — unproved_rule:** No factorization, multiplicity or measure calculation establishes this denominator.

**Repair and cost:** Derive the representation-dependent determinant normalization.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_isometry_group

**Source:** PDF 136:33-34; editor LF 6665:1.

**Assertion:** The isometry group of round S9 is SO10 and its cover acts on spinors.

**Premises:** Orientation-preserving connected isometries; spin structure.

**Assessment — qualification_needed:** The full round-sphere isometry group is O10; SO10 is its connected orientation-preserving part. Ambient and intrinsic spin actions require distinction.

**Repair and cost:** Specify the symmetry subgroup and spin lift.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_half_spin_dimension

**Source:** PDF 136:34-38; editor LF 6666:1.

**Assertion:** Spin10 has two complex half-spin representations of dimension sixteen.

**Premises:** Even-dimensional spin representation theory.

**Assessment — standard_representation_import:** The dimension is a standard ambient representation fact; its proof and restriction to the chosen fields are not supplied here.

**Repair and cost:** Import the representation theorem and construct the relevant restriction.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_contact_chirality

**Source:** PDF 136:36-40; editor LF 6668:1.

**Assertion:** These half-spin representations are the contact chiral subsectors on S9, fixing framing sixteen.

**Premises:** Intrinsic Spin9 and contact Spin8 reductions.

**Assessment — unproved_identification:** Odd-dimensional intrinsic spinors and a contact reduction are not the two ambient Spin10 half-spin bundles by declaration.

**Repair and cost:** Specify the bundles, reductions, branching and determinant action.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_sixtyfour_count

**Source:** PDF 136:41-45; editor LF 6673:1.

**Assertion:** Two to the sixth equals twice the real dimension of a sixteen-complex-dimensional half-spin module.

**Premises:** Supplied dimensions.

**Assessment — correct_arithmetic_only:** The equality 64=2 times 32 does not construct a state identification.

**Repair and cost:** Keep the numerical equality separate from its physical interpretation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_chirality_doubling

**Source:** PDF 136:42-44; editor LF 6674:1.

**Assertion:** Torsion-induced chirality doubles the real fermionic degrees of freedom.

**Premises:** Section 2.5 chirality mechanism.

**Assessment — unproved_degeneracy:** An operation named chirality does not by itself duplicate independent physical states.

**Repair and cost:** Construct the state representation, constraints and multiplicity.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_same_states

**Source:** PDF 136:45-48; editor LF 6677:1.

**Assertion:** The bosonic and fermionic framings encode the same underlying degrees of freedom.

**Premises:** A bijection and compatible observables.

**Assessment — unsupported_identification:** Equal numerical counts do not identify state sets, dynamics or determinants.

**Repair and cost:** Construct the map and show it preserves the required structures.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_orthogonal_weights

**Source:** PDF 137:3-9; editor LF 6686:1.

**Assertion:** The isometric S1 action gives an orthogonal winding decomposition of the torsion norm.

**Premises:** Unitary circle action and invariant operator domains.

**Assessment — conditional_standard_decomposition:** Fourier orthogonality is available once the field realization and domain invariance are established.

**Repair and cost:** Define the Hilbert realization, circle action and decomposition convergence.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_positive_weights

**Source:** PDF 137:6-9; editor LF 6689:1.

**Assertion:** Only winding weights n at least one occur.

**Premises:** Physical selection excluding zero and negative weights.

**Assessment — unproved_restriction:** An isometric circle action ordinarily allows all integer weights; no selection is given here.

**Repair and cost:** Derive the restriction and account for reality or conjugation relations.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_global_angle

**Source:** PDF 137:9-9; editor LF 6692:1.

**Assertion:** Each winding field has the global expression tn(x) exp(in theta).

**Premises:** A compatible Hopf-bundle trivialization.

**Assessment — local_expression_requires_patching:** A global fiber angle cannot be assumed on the nontrivial Hopf bundle. Local coefficients transform as associated-bundle sections.

**Repair and cost:** State local charts and transition laws or use equivariant sections.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_one_mass

**Source:** PDF 137:10-10; editor LF 6693:1.

**Assertion:** Each independent Gaussian winding integral yields one mass eigenvalue.

**Premises:** Mass observable and spectral state selection.

**Assessment — unproved_spectral_reduction:** A weight subspace can contain many eigenlevels. A determinant is not one mass eigenvalue.

**Repair and cost:** Define the propagator or mass operator and identify its poles or spectrum.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_mass_theorem

**Source:** PDF 137:11-16; editor LF 6694:1.

**Assertion:** The determinant and knot correction yield the displayed three-generation neutrino mass formula.

**Premises:** Kinetic determinant, sector multiplicity and physical mass map.

**Assessment — unproved_assembly:** Several premises below are unsupported or inconsistent, and no determinant-to-mass identity is provided.

**Repair and cost:** Rebuild the derivation after specifying the field, domain, normalization and mass observable.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_only_input

**Source:** PDF 137:17-18; editor LF 6700:1.

**Assertion:** Every coefficient is geometric and the only empirical input is the electroweak VEV.

**Premises:** All normalization and selection choices derived.

**Assessment — overstated_determination:** Framing, statistics, sector selection, torsion and physical identifications remain additional supplied choices.

**Repair and cost:** Expose every input and prove uniqueness before making this claim.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_proof_gaussian

**Source:** PDF 137:19-21; editor LF 6702:1.

**Assertion:** The norm action gives a fermionic Delta2 determinant and one mass per winding.

**Premises:** Earlier Hessian, statistics and mass identifications.

**Assessment — inherits_failed_premises:** The preceding norm Hessian and statistics claims do not support this step.

**Repair and cost:** Derive the quadratic operator and integral for the actual fields.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.norm_squared_hessian.

## neutrino_peter_weyl_factor

**Source:** PDF 137:21-22; editor LF 6704:1.

**Assertion:** The multiplicity n+1 is supplied by SU2 Peter-Weyl theory on S9.

**Premises:** A representation restriction from the S9 field to SU2.

**Assessment — missing_branching_argument:** An S3/SU2 multiplicity does not automatically transfer to a fixed Hopf weight on S9.

**Repair and cost:** Construct the restriction and count its independent field modes.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_proof_kappa

**Source:** PDF 137:22-24; editor LF 6705:1.

**Assertion:** The zeta derivative minus 0.41364 and framing sixteen fix the coupling.

**Premises:** Regularized determinant and framing convention.

**Assessment — unreplayed_normalization:** The numerical determinant and its physical normalization are separate outstanding obligations.

**Repair and cost:** Reconstruct the spectral continuation and derive the coupling map.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_proof_scale

**Source:** PDF 137:24-24; editor LF 6707:1.

**Assertion:** The scale is sqrt(2pi) times v times kappa9 to the fourth power.

**Premises:** Scale prescription and chosen form degree.

**Assessment — unproved_scale_map:** The exponent and volume factor have not been derived from the stated two-form action.

**Repair and cost:** Derive the dimensions and normalization from that action.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_proof_linear

**Source:** PDF 137:25-29; editor LF 6708:1.

**Assertion:** The reciprocal Clifford radius fixes a9 exactly to sqrt5.

**Premises:** Helicity-to-radius identification.

**Assessment — inconsistent_with_later_product:** The later displayed product retains a nonunit exponential factor before dropping it.

**Repair and cost:** Keep the actual coefficient and derive its geometric identification.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.printed_neutrino_coefficient_lt.

## neutrino_proof_quadratic

**Source:** PDF 137:30-31; editor LF 6713:1.

**Assertion:** Lens torsion and the S7 correction fix the stated quadratic coefficient.

**Premises:** Lens-sector identification and triality determinant correction.

**Assessment — unproved_coefficient:** Neither the rank divisor nor the triality correction is calculated from a spectral family here.

**Repair and cost:** Compute the specified sector determinant and correction.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_proof_knot

**Source:** PDF 137:31-33; editor LF 6714:1.

**Assertion:** Reidemeister torsion fixes the knot correction with exponent zeta3 divided by 8pi squared.

**Premises:** Coefficient system, knot complement and determinant gluing.

**Assessment — unproved_torsion_transfer:** Earlier knot and torsion normalization gaps are inherited.

**Repair and cost:** Specify the representation and bases and prove the determinant identity.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_contact_volume

**Source:** PDF 137:34-36; editor LF 6717:1.

**Assertion:** The contact normalization gives N9=32pi to the fifth power.

**Premises:** Earlier contact-form normalization convention.

**Assessment — conditional_normalization:** Substituting n=4 is consistent with the supplied convention; the convention is not a physical coupling derivation.

**Repair and cost:** Retain its normalization dependence.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s9_eigenvalues

**Source:** PDF 137:37-39; editor LF 6720:1.

**Assertion:** The coexact two-form Laplacian on the unit S9 has eigenvalues (k+2)(k+6), k at least one.

**Premises:** Round metric and the coexact Laplacian domain.

**Assessment — standard_spectral_import:** The formula agrees with the cited spherical-form spectrum after indexing; it does not establish the action Hessian.

**Repair and cost:** Import the spectral theorem with radius and domain conventions.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.supplied_s9_spectrum_gap.

## neutrino_s9_multiplicity

**Source:** PDF 137:40-42; editor LF 6723:1.

**Assertion:** The stated SO10 representation gives the displayed polynomial multiplicity.

**Premises:** Weyl dimension formula and representation identification.

**Assessment — partially_checked_import:** The lowest value 120 and shifted polynomial identity are checked; the full Weyl derivation remains open.

**Repair and cost:** Derive the representation and every multiplicity, not just the first value.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.s9_multiplicity_centering, GaugeNeutrinoModeObstructions.lowest_s9_multiplicity.

## neutrino_zeta_split

**Source:** PDF 137:43-51; editor LF 6726:1.

**Assertion:** The factored eigenvalues permit the displayed sum of logarithms for the zeta derivative.

**Premises:** Analytic continuation and regularized factorization.

**Assessment — regularization_justification_missing:** The ordinary sum diverges. Splitting regularized factors requires an argument; no nonzero anomaly is asserted by this review.

**Repair and cost:** Define the convergence half-plane and continuation and justify the derivative identity.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_hurwitz_evaluation

**Source:** PDF 138:3-6; editor LF 6740:1.

**Assertion:** Hurwitz-zeta derivatives evaluate the S9 determinant derivative to minus 0.41364.

**Premises:** Explicit continuation formula and numerical error control.

**Assessment — numerical_replay_pending:** No complete continuation and error-controlled evaluation has yet been independently replayed.

**Repair and cost:** Supply and check the exact coefficient expansion and an enclosing numerical evaluation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_sign_convention

**Source:** PDF 138:7-9; editor LF 6744:1.

**Assertion:** The L2 action forces a fermionic sign opposite the lower-shell convention.

**Premises:** Statistics and determinant measure.

**Assessment — false_implication:** The displayed action form does not establish either field statistics or determinant exponent.

**Repair and cost:** Derive the integral from stated fields and measure.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_coupling_formula

**Source:** PDF 138:10-10; editor LF 6747:1.

**Assertion:** The coupling is exp(-0.41364/16) divided by 32pi to the fifth power.

**Premises:** Supplied determinant value, framing and contact normalization.

**Assessment — supplied_normalization:** The algebra assembles selected factors but does not establish their physical coupling role.

**Repair and cost:** Derive the normalization and separately verify the determinant input.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_middle_four_form

**Source:** PDF 138:11-14; editor LF 6748:1.

**Assertion:** Star-d on S9 acts at middle degree four, so p=4 enters the scale exponent.

**Premises:** Identification of the scale prescription with the chosen kinetic field.

**Assessment — unpaid_operator_change:** The degree statement is correct for middle-degree curl, but the action determinant is on two-forms.

**Repair and cost:** Use one specified field/operator or derive the bridge between them.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_scale_value

**Source:** PDF 138:15-19; editor LF 6752:1.

**Assertion:** The resulting shell scale is approximately 6.052 times ten to minus eleven MeV.

**Premises:** Supplied v, coupling, framing and power.

**Assessment — numerical_formula_replay_pending:** The quoted value has not yet been independently reconstructed with controlled error; its derivation has prior gaps.

**Repair and cost:** Replay the displayed formula and expose all unit and normalization inputs.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_normalization_absorption

**Source:** PDF 138:20-24; editor LF 6757:1.

**Assertion:** The L2 action absorbs the contact normalization in the analogous helicity product.

**Premises:** A comparison of lower-shell and S9 functional measures.

**Assessment — unproved_measure_identity:** No action or measure transformation is supplied to justify the changed product.

**Repair and cost:** Derive the relation rather than canceling selected formal factors.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_kappa_product

**Source:** PDF 138:25-28; editor LF 6762:1.

**Assertion:** Multiplying kappa9 by N9 leaves exp(-0.41364/16), approximately 0.97447.

**Premises:** Displayed supplied factors.

**Assessment — conditional_algebra:** The cancellation is algebraically consistent and the resulting factor is strictly below one.

**Repair and cost:** Keep the nonunit factor and quantify any approximation.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.printed_neutrino_coefficient_lt.

## neutrino_smallness

**Source:** PDF 138:29-30; editor LF 6766:1.

**Assertion:** The correction is exponentially close to unity.

**Premises:** A stated asymptotic parameter and error bound.

**Assessment — unquantified_approximation:** Being written as an exponential does not make a roughly 2.6 percent correction asymptotically negligible.

**Repair and cost:** Specify the small parameter and bound its effect on mass ratios.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_clifford_radius

**Source:** PDF 138:30-32; editor LF 6767:1.

**Assertion:** The equal-coordinate Clifford torus in the unit S9 has coordinate radius 1/sqrt5.

**Premises:** Unit radius and equal coordinate moduli in C5.

**Assessment — correct_geometric_normalization:** The sum of five equal squared moduli is one; the physical helicity identification remains separate.

**Repair and cost:** State this normalization and derive the field-to-torus relation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_linear_product

**Source:** PDF 138:33-41; editor LF 6770:1.

**Assertion:** The full linear coefficient is exp(-0.41364/16) times sqrt5.

**Premises:** The displayed coupling and reciprocal radius prescription.

**Assessment — conditional_formula_with_missing_framing_explanation:** The product retains a nonunit exponential; the prose mentions a framing factor absent as a separate multiplier.

**Repair and cost:** Clarify the framing convention and retain the actual assembled coefficient.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.printed_neutrino_coefficient_lt.

## neutrino_leading_approximation

**Source:** PDF 139:3-6; editor LF 6784:1.

**Assertion:** The linear coefficient is approximately sqrt5.

**Premises:** A tolerated numerical approximation.

**Assessment — approximation_requires_error_budget:** The actual stated coefficient is strictly smaller; replacing it changes the exponent by a term proportional to generation.

**Repair and cost:** Bound the resulting changes in each predicted mass.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.printed_neutrino_coefficient_lt.

## neutrino_common_prefactor

**Source:** PDF 139:7-9; editor LF 6788:1.

**Assertion:** The nonunit exponential correction can be absorbed in one O(1) prefactor, making a9 exactly sqrt5.

**Premises:** A single common scale for all generations.

**Assessment — false_common_prefactor_claim:** If nonzero A exp(a)=B exp(b) and A exp(2a)=B exp(2b), then a=b. The two displayed coefficients are unequal.

**Repair and cost:** Retain the original coefficient or derive an explicit generation-dependent normalization.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.common_prefactor_forces_same_slope, GaugeNeutrinoModeObstructions.printed_neutrino_prefactor_impossible.

## neutrino_rank_coefficient

**Source:** PDF 139:10-17; editor LF 6791:1.

**Assertion:** The rank-eight contact distribution fixes the leading coefficient to -zeta3/8 by the lens-sector mechanism.

**Premises:** Lens-sector identification and a rank-to-determinant formula.

**Assessment — unproved_coefficient:** A rank count alone does not determine a spectral coefficient, and the earlier lens argument has unresolved defects.

**Repair and cost:** Derive the actual restricted operator and compute the coefficient.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_parity_sign

**Source:** PDF 139:18-20; editor LF 6799:1.

**Assertion:** The same odd complex parity of S3 and S9 fixes the negative sign, opposite S5.

**Premises:** A coherent complex dimension and orientation convention.

**Assessment — inconsistent_stated_parity_rule:** The real spheres are odd dimensional; their complex ambient dimensions are two and five, while the displayed base indices one and four also differ in parity.

**Repair and cost:** Give an explicit orientation and operator calculation of the sign.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_unique_subshell

**Source:** PDF 139:21-22; editor LF 6802:1.

**Assertion:** S9 uniquely contains S7 as a Hopf sub-shell.

**Premises:** A distinguished inclusion or reduction.

**Assessment — unjustified_uniqueness:** The usual linear inclusions have many symmetry-related choices; inclusion alone does not distinguish one.

**Repair and cost:** Specify the selected inclusion and prove the required invariance.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_quaternionic_fibration

**Source:** PDF 139:21-22; editor LF 6802:1.

**Assertion:** The fibration S3 to S7 to S4 is internal to the complex Hopf hierarchy.

**Premises:** Quaternionic structure and comparison maps.

**Assessment — unpaid_change_of_fibration:** This is the quaternionic Hopf fibration, distinct from the complex circle Hopf fibration.

**Repair and cost:** Construct the additional structure and the maps used in the determinant argument.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_so8_triality

**Source:** PDF 139:23-26; editor LF 6804:1.

**Assertion:** SO8 has an order-three automorphism permuting its vector and two spinor representations.

**Premises:** Global descent of Spin8 triality.

**Assessment — wrong_global_group:** Triality acts on the Lie algebra and Spin8; its permutation of central kernels does not descend to the specified vector SO8 quotient.

**Repair and cost:** Use Spin8 with the correct representations and track the quotient kernels.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_triality_spectra

**Source:** PDF 139:27-28; editor LF 6808:1.

**Assertion:** Triality makes the three contributions to the fixed S7 determinant equal.

**Premises:** Intertwining bundles, operators, domains and boundary conditions.

**Assessment — unproved_intertwining:** An abstract outer automorphism alone does not identify the three specific geometric spectral problems.

**Repair and cost:** Construct the operator intertwiners and prove spectrum and multiplicity equality.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_adjoint_weight

**Source:** PDF 139:28-30; editor LF 6809:1.

**Assertion:** Equality of three eight-dimensional sectors distributes spectral weight over 28 adjoint generators.

**Premises:** A normalized representation trace or measure.

**Assessment — unsupported_normalization:** Equality of three contributions does not imply division by the dimension of a different representation.

**Repair and cost:** Derive the trace and coupling normalization.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_triality_correction

**Source:** PDF 139:31-36; editor LF 6812:1.

**Assertion:** The S7 correction is -zeta3 squared divided by 8 times 28 and is a second-order spectral effect.

**Premises:** A perturbative determinant family and expansion.

**Assessment — uncomputed_correction:** The product and order are asserted; no operator variation, expansion parameter or remainder is given.

**Repair and cost:** Compute the determinant variation and bound its remainder.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_combined_quadratic

**Source:** PDF 139:37-38; editor LF 6818:1.

**Assertion:** The combined coefficient is -zeta3/8 times (1+zeta3/28), approximately -0.15671.

**Premises:** Two supplied component coefficients.

**Assessment — conditional_algebra_unproved_inputs:** The addition is consistent with the supplied components; it does not validate either spectral derivation.

**Repair and cost:** Retain the coefficient as supplied until both contributions are established.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_triality_percent

**Source:** PDF 139:39-40; editor LF 6820:1.

**Assertion:** The relative correction is approximately 4.3 percent and affects mass splittings.

**Premises:** Supplied correction and mass map.

**Assessment — conditional_numerical_statement:** A relative zeta3/28 correction follows from the formula, but the physical prediction and numerical replay remain unverified.

**Repair and cost:** Recompute the masses with controlled errors and the same observable.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_improved_fit

**Source:** PDF 139:40-41; editor LF 6821:1.

**Assertion:** Triality improves the comparison from about 1.5 sigma to 0.2 sigma.

**Premises:** Correct observable, data edition and predicted masses.

**Assessment — unsupported_comparison:** The later comparison confuses Delta m31 squared with the cited Delta m32 squared; improving that mismatched number is not a derivation.

**Repair and cost:** Use matching observables and state model and experimental uncertainties.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.rounded_neutrino_delta32_below_pdg.

## neutrino_generation_knots

**Source:** PDF 140:3-6; editor LF 6828:1.

**Assertion:** The S3 to S9 inclusion fixes the three labels unknot, Hopf link and trefoil.

**Premises:** Preferred inclusion and generation-to-knot map.

**Assessment — unproved_label_transfer:** Inclusion alone does not classify the S9 states or select exactly these lower-shell knot types.

**Repair and cost:** Define the projection or restriction and prove its knot and generation properties.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_knot_correction_formula

**Source:** PDF 140:7-9; editor LF 6832:1.

**Assertion:** The subleading correction equals beta9 n(n+1)/2 plus sigma9 log torsion.

**Premises:** Specified determinant expansion and coefficient system.

**Assessment — unproved_correction:** The form and coefficients are imported without a new complement spectral calculation.

**Repair and cost:** Derive the correction from a defined determinant gluing problem.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_beta_value

**Source:** PDF 140:10-10; editor LF 6835:1.

**Assertion:** Beta9 equals zeta5 divided by 8pi to the fourth power, approximately 0.001331.

**Premises:** Supplied higher spectral coefficient.

**Assessment — unproved_coefficient:** The displayed number is not an independently derived higher coefficient in this review.

**Repair and cost:** Calculate and enclose the coefficient from the actual family.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_sigma_value

**Source:** PDF 140:11-11; editor LF 6836:1.

**Assertion:** Sigma9 equals zeta3 divided by 8pi squared, approximately 0.01522.

**Premises:** Supplied torsion exponent.

**Assessment — unproved_coefficient:** No determinant identity establishes this exponent for the stated two-form problem.

**Repair and cost:** Derive the exponent with fixed normalization conventions.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_torsion_values

**Source:** PDF 140:12-13; editor LF 6837:1.

**Assertion:** The three universal torsion normalizations are 1, 4 and 3.

**Premises:** Acyclic local systems, bases and knot-complement conventions.

**Assessment — inherits_torsion_obstructions:** The earlier Hopf-link value and coefficient-system ambiguities have not been repaired.

**Repair and cost:** Specify the local system and bases and recompute each invariant.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_beta_universality

**Source:** PDF 140:14-15; editor LF 6839:1.

**Assertion:** The same beta coefficient is universal across all shells.

**Premises:** A shell-independent spectral identity.

**Assessment — unproved_universality:** The existence of an S3 label does not make all higher-shell determinant coefficients identical.

**Repair and cost:** Prove the transfer theorem and its normalization.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_sigma_doubling

**Source:** PDF 140:15-19; editor LF 6840:1.

**Assertion:** Chern-Simons structure halves the lower-shell torsion coupling, so sigma9 is twice sigma5.

**Premises:** Comparison of functional integrals and gluing measures.

**Assessment — unproved_factor_two:** Naming the action type does not supply the factor in the knot-to-shell determinant coupling.

**Repair and cost:** Derive both integrals with compatible fields, measures and boundary data.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_complete_mass_formula

**Source:** PDF 140:20-25; editor LF 6845:1.

**Assertion:** Assembling the displayed contributions gives the complete three-generation neutrino mass formula.

**Premises:** All component formulas and physical mass identification.

**Assessment — unproved_assembly:** The assembly inherits the norm, statistics, coefficient and torsion gaps; its numerical output has not yet been replayed.

**Repair and cost:** Reconstruct and validate the entire chain, retaining each supplied input explicitly.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_boxed_scale

**Source:** PDF 140:26-29; editor LF 6851:1.

**Assertion:** The boxed scale uses sqrt(2pi) v kappa9 to the fourth power.

**Premises:** Specified units and scale prescription.

**Assessment — unproved_scale_normalization:** The whole 2pi is under the square root in the image; the degree-four prescription still does not follow from the two-form action.

**Repair and cost:** Use the source-faithful formula and derive its field and unit normalization.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_boxed_coupling

**Source:** PDF 140:30-30; editor LF 6855:1.

**Assertion:** The boxed coupling uses the determinant number divided by framing sixteen.

**Premises:** Supplied determinant and framing.

**Assessment — unreplayed_input:** The determinant value and its coupling interpretation remain separate open checks.

**Repair and cost:** Verify the determinant and derive the physical coupling map.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_boxed_linear

**Source:** PDF 140:31-33; editor LF 6856:1.

**Assertion:** The boxed linear coefficient is exactly sqrt5.

**Premises:** Discarding the nonunit exponential in the earlier product.

**Assessment — inconsistent_exact_replacement:** The earlier product gives a strictly smaller coefficient that cannot be absorbed by a common prefactor.

**Repair and cost:** Restore the factor or derive the stated sector-dependent replacement.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.printed_neutrino_prefactor_impossible.

## neutrino_boxed_quadratic

**Source:** PDF 140:34-34; editor LF 6859:1.

**Assertion:** The boxed quadratic coefficient includes the S7 triality correction.

**Premises:** Supplied lens and triality coefficients.

**Assessment — unproved_coefficient:** The expression repeats the uncomputed correction without an independent derivation.

**Repair and cost:** Calculate its two contributions from defined operators.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_boxed_knot_coefficients

**Source:** PDF 140:35-36; editor LF 6860:1.

**Assertion:** The boxed beta and sigma are the two stated odd-zeta ratios.

**Premises:** Supplied spectral and torsion normalization.

**Assessment — unproved_coefficients:** Restating these ratios does not prove their determinant origin.

**Repair and cost:** Establish the expansion and gluing identities.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_vev_input

**Source:** PDF 140:37-37; editor LF 6862:1.

**Assertion:** The value v=246220 MeV is the sole unit-conversion scale.

**Premises:** An empirical electroweak scale and its uncertainty.

**Assessment — supplied_empirical_input:** This numerical scale is an input; geometry has not established its value or uncertainty.

**Repair and cost:** State its provenance, precision and role in every predicted mass.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_no_parameters

**Source:** PDF 140:37-38; editor LF 6862:1.

**Assertion:** No free parameters or other inputs are introduced.

**Premises:** Uniqueness of all selections and normalizations.

**Assessment — overclaim:** The preceding statistics, framing, coefficient, sector and observable choices remain supplied or unproved.

**Repair and cost:** List these choices and prove the asserted uniqueness.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_printed_masses

**Source:** PDF 141:3-8; editor LF 6869:1.

**Assertion:** Evaluation of the full formula gives masses 0.000970, 0.008708 and 0.049604 eV.

**Premises:** Faithful complete formula and numerical evaluation.

**Assessment — formula_replay_pending:** The strings are available for exact arithmetic checks; their production by the boxed formula has not yet been independently verified.

**Repair and cost:** Replay the boxed formula with error bounds and the stated units.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_delta21

**Source:** PDF 141:7-7; editor LF 6873:1.

**Assertion:** The printed masses give Delta m21 squared approximately 7.489 times ten to minus five eV squared.

**Premises:** Printed mass strings.

**Assessment — checked_output_arithmetic:** The exact difference is 0.000074888364 eV squared. This checks the strings, not the full mass formula.

**Repair and cost:** Retain the limited arithmetic scope.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.printed_neutrino_splittings.

## neutrino_delta31

**Source:** PDF 141:8-8; editor LF 6874:1.

**Assertion:** The printed masses give Delta m31 squared approximately 2.460 times ten to minus three eV squared.

**Premises:** Printed mass strings.

**Assessment — checked_output_arithmetic:** The exact difference is 0.002459615916 eV squared; Delta m32 squared is instead 0.002384727552.

**Repair and cost:** Keep the two observables distinct.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.printed_neutrino_splittings, GaugeNeutrinoModeObstructions.neutrino_splitting_index_identity.

## neutrino_pdg_comparison

**Source:** PDF 141:5-11; editor LF 6871:1.

**Assertion:** Both quoted splittings agree with the cited PDG data within about 0.2 sigma.

**Premises:** Same observable and 2024 data edition.

**Assessment — wrong_observable_comparison:** The cited normal-ordering PDG value is Delta m32 squared, 2.455 plus or minus 0.028 times ten to minus three. The printed masses fall below its lower edge even after their rounding uncertainty.

**Repair and cost:** Compare Delta m32 squared to Delta m32 squared, propagate errors and correct the cited edition values.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.rounded_neutrino_delta32_below_pdg.

## neutrino_normal_ordering

**Source:** PDF 141:12-12; editor LF 6878:1.

**Assertion:** The prediction has normal ordering.

**Premises:** Printed output masses and the physical eigenstate identification.

**Assessment — conditional_on_supplied_outputs:** The three displayed numbers are increasing; their origin and physical interpretation remain unproved.

**Repair and cost:** Verify the formula and distinguish this ordering from an independently established spectrum.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_lightest_mass

**Source:** PDF 141:13-13; editor LF 6879:1.

**Assertion:** The lightest mass is approximately 0.00097 eV.

**Premises:** First supplied mass output.

**Assessment — prediction_replay_pending:** This repeats the first numerical string rather than providing an independent mass determination.

**Repair and cost:** Derive and enclose the mass from the complete model.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_mass_sum

**Source:** PDF 141:14-15; editor LF 6880:1.

**Assertion:** The predicted sum is approximately 0.059 eV.

**Premises:** Printed mass strings.

**Assessment — conditional_arithmetic:** The three printed strings sum to 0.059282 eV; this does not validate the formula producing them.

**Repair and cost:** State the rounding and input dependence.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_planck_bound

**Source:** PDF 141:14-15; editor LF 6880:1.

**Assertion:** The sum lies below the Planck bound 0.12 eV.

**Premises:** Specified cosmological model, data combination and confidence level.

**Assessment — conditional_empirical_comparison:** The quoted Planck 95 percent bound depends on its model and CMB, lensing and BAO combination.

**Repair and cost:** State those assumptions and avoid a model-independent interpretation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_actions

**Source:** PDF 141:16-19; editor LF 6882:1.

**Assertion:** The shell summary consistently assigns Chern-Simons actions to S3 and S5 and an L2 Delta2 action to S9.

**Premises:** Valid field actions and Hessians.

**Assessment — repeats_action_obstructions:** The S5 global action vanishes and the S9 norm does not have the asserted independent-T Laplacian Hessian.

**Repair and cost:** Repair the actions before retaining this comparison table.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.norm_squared_hessian.

## neutrino_table_degree

**Source:** PDF 141:20-20; editor LF 6886:1.

**Assertion:** The relevant form degrees in the three shells are one, two and four.

**Premises:** The governing operators listed immediately above.

**Assessment — inconsistent_s9_degree:** The S9 table lists Delta2 on two-forms but uses form degree four.

**Repair and cost:** Derive a common rule from the actual fields rather than changing degree in the scale formula.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_contact

**Source:** PDF 141:21-21; editor LF 6887:1.

**Assertion:** The contact normalizations are 4pi squared, 8pi cubed and 32pi to the fifth power.

**Premises:** One fixed contact-form convention.

**Assessment — conditional_normalizations:** These repeat convention-dependent geometric normalizations, not physical coupling determinations.

**Repair and cost:** State and retain the convention across all shells.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_framing

**Source:** PDF 141:22-22; editor LF 6888:1.

**Assertion:** The framings are six, six and sixteen.

**Premises:** Orbit-framing and spin-component normalization rules.

**Assessment — unproved_framing_choices:** The table repeats distinct unproved normalization mechanisms.

**Repair and cost:** Supply the actual determinant normalization for each shell.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_powers

**Source:** PDF 141:23-23; editor LF 6889:1.

**Assertion:** Dividing framing by form degree gives scale powers six, three and four.

**Premises:** The unproved framing-over-degree rule.

**Assessment — correct_arithmetic_unproved_rule:** The divisions are elementary; they do not prove the power prescription or its S9 degree change.

**Repair and cost:** Derive the rule and use a consistent field degree.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_volume

**Source:** PDF 141:24-30; editor LF 6890:1.

**Assertion:** The shell volume factors are sqrt(2pi), 2pi/sqrt3 and sqrt(2pi).

**Premises:** A physical normalization linking these factors to the scale.

**Assessment — supplied_factors:** No common action-to-scale calculation establishes the three factors.

**Repair and cost:** Derive them with fixed measure and unit conventions.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_statistics

**Source:** PDF 141:31-31; editor LF 6897:1.

**Assertion:** The lower-shell spectral corrections are bosonic and the S9 one is fermionic.

**Premises:** Field statistics and operator conventions.

**Assessment — unproved_statistics_assignment:** The action label does not imply the claimed statistics or determinant sign.

**Repair and cost:** Specify fields and measures and evaluate the corresponding integral.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_linear

**Source:** PDF 141:32-34; editor LF 6898:1.

**Assertion:** The linear coefficients are 8.528, 3.564 and sqrt5.

**Premises:** Earlier coefficient derivations.

**Assessment — inherits_coefficient_gaps:** The table repeats earlier unsupported normalizations and the exact sqrt5 replacement error.

**Repair and cost:** Repair and replay the coefficient derivations.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.printed_neutrino_prefactor_impossible.

## neutrino_table_quadratic

**Source:** PDF 141:35-35; editor LF 6901:1.

**Assertion:** The three quadratic coefficients follow the displayed odd-zeta pattern.

**Premises:** Earlier sector determinant and triality calculations.

**Assessment — unproved_pattern:** A repeated numerical pattern is not a derivation from the specified operators.

**Repair and cost:** Calculate all coefficients under one consistent convention.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_torsion

**Source:** PDF 141:36-36; editor LF 6902:1.

**Assertion:** The torsion exponents are absorbed, zeta3/(16pi squared), and zeta3/(8pi squared).

**Premises:** Valid absorption and factor-two determinant identities.

**Assessment — unproved_normalization_relations:** The claimed absorption and halving have not been established.

**Repair and cost:** Derive each measure and gluing normalization.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_table_multiplicity

**Source:** PDF 141:37-38; editor LF 6903:1.

**Assertion:** Only the quark shell has a doublet, caused by its (2,0)/(1,1) splitting.

**Premises:** Physical state multiplicity and type decomposition.

**Assessment — unproved_state_identification:** Differential-form type counts do not by themselves identify particle doublets; the previous review records the gap.

**Repair and cost:** Construct the physical state representation and observable splitting.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_circle_first_mode

**Source:** PDF 141:40-44; editor LF 6906:1.

**Assertion:** On the unit S1 fiber, star-d sends exp(i theta) to i exp(i theta).

**Premises:** Scalar functions, unit coordinate and orientation.

**Assessment — correct_coordinate_eigenfunction:** The derivative is correct; the identification with the manuscript operator needs its coordinate convention.

**Repair and cost:** Retain this eigenfunction and include the other integer Fourier modes.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.circle_fourier_derivative.

## neutrino_two_force_count

**Source:** PDF 141:44-45; editor LF 6910:1.

**Assertion:** This one complex eigenvalue encodes exactly two massless forces.

**Premises:** Field-state representation and physical kinetic operator.

**Assessment — unsupported_particle_count:** Real and imaginary components of one eigenvalue are not two independently established field modes.

**Repair and cost:** Construct the particle states, polarizations and mass operator.

**Formal status:** Kernel checks cover the specified subclaim only; geometric, empirical and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.imaginary_eigenvalue_has_nonzero_square.

## neutrino_photon_identification

**Source:** PDF 141:46-47; editor LF 6912:1.

**Assertion:** The zero real part is the photon connection with an unknotted flat complement.

**Premises:** Eigenvalue-to-field and knot-complement identifications.

**Assessment — unproved_physical_and_topological_maps:** A zero real part does not establish a photon or a globally flat physical complement.

**Repair and cost:** Derive the gauge field, observable spectrum and topology map separately.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_graviton_identification

**Source:** PDF 141:48-49; editor LF 6914:1.

**Assertion:** The imaginary part is a graviton forced by c1 nonzero, with figure-eight knot type.

**Premises:** Curvature-to-torsion, spin-two and knot maps.

**Assessment — unproved_identifications:** A nonzero Chern class does not supply these torsion, state and knot conclusions.

**Repair and cost:** Construct the torsion field, spin-two representation and knot invariant.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_unique_circle_mode

**Source:** PDF 142:3-6; editor LF 6921:1.

**Assertion:** Chern number one leaves exactly one winding and the unique eigenvalue i.

**Premises:** A physical restriction eliminating every other integer Fourier mode.

**Assessment — false_mode_uniqueness:** Actual nonzero quotient-circle modes exist for every integer, and the n=2 derivative differs from the claimed eigenvalue i. Chern degree on the base does not truncate the fiber function algebra.

**Repair and cost:** Replace uniqueness by the full spectrum and derive any physical sector restriction.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.circle_fourier_derivative, GaugeNeutrinoModeObstructions.circle_second_mode_not_first_eigenvalue, GaugeNeutrinoModeObstructions.circle_all_modes_nonzero.

## neutrino_zero_real_mass

**Source:** PDF 142:7-8; editor LF 6925:1.

**Assertion:** The zero real part of i yields the massless photon with flat topology.

**Premises:** A positive kinetic operator and its physical mass map.

**Assessment — invalid_mass_inference:** A purely imaginary first-order eigenvalue can have nonzero negative square: -i squared equals one. Real-part zero is not a mass theorem.

**Repair and cost:** Specify the physical operator and prove its zero modes and polarizations.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.imaginary_eigenvalue_has_nonzero_square.

## neutrino_chern_torsion

**Source:** PDF 142:8-10; editor LF 6926:1.

**Assertion:** Nonzero first Chern class forces nonvanishing Cartan torsion and hence a graviton.

**Premises:** Identification between bundle curvature and Cartan torsion.

**Assessment — unproved_geometric_identification:** A Chern class measures curvature topology; the displayed torsion field and spin-two state require separate constructions.

**Repair and cost:** Define the solder form, connection, torsion and physical representation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_amphichiral_zero_mass

**Source:** PDF 142:10-11; editor LF 6928:1.

**Assertion:** Amphichiral cancellation of integrated torsion makes the mode massless.

**Premises:** A relation between a signed integral and a kinetic spectral threshold.

**Assessment — invalid_gap_inference:** A zero signed integral does not prove a zero eigenvalue or vanishing physical mass.

**Repair and cost:** Derive the kinetic operator and construct a normalizable zero mode.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_fourfold_rotation

**Source:** PDF 142:12-14; editor LF 6930:1.

**Assertion:** Multiplication by i has order four on the proposed fiber mode.

**Premises:** Complex scalar multiplication and identification with the physical generator.

**Assessment — correct_algebra_unproved_generator_map:** The powers of i are correct, but they do not define a particular knot or graviton generator.

**Repair and cost:** Retain the algebra and construct the asserted action on physical states.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_rotation_mirror

**Source:** PDF 142:15-17; editor LF 6933:1.

**Assertion:** Fourfold rotational symmetry identifies the knot with its mirror.

**Premises:** An orientation-reversing ambient equivalence.

**Assessment — unsupported_amphichirality:** A fourfold rotation alone supplies no orientation-reversing equivalence; time reversal of equations does not identify every solution with its mirror.

**Repair and cost:** Construct the ambient equivalence and its action on the state.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_four_crossings

**Source:** PDF 142:17-18; editor LF 6935:1.

**Assertion:** The fourfold structure produces exactly four alternating crossings.

**Premises:** A relation between symmetry order and minimal crossing number.

**Assessment — false_crossing_inference:** A round unknot has fourfold rotational symmetry and crossing number zero.

**Repair and cost:** Provide an explicit embedded knot and prove its minimal crossing number and alternating property.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_figure_eight_classification

**Source:** PDF 142:18-18; editor LF 6936:1.

**Assertion:** The unique prime alternating amphichiral four-crossing knot is the figure-eight.

**Premises:** Established knot classification and all stated hypotheses.

**Assessment — conditional_classification_import:** The classification fact does not establish the missing primeness, nontriviality and crossing hypotheses for this orbit.

**Repair and cost:** Import the classification with its hypotheses and prove those hypotheses separately.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_unified_forces

**Source:** PDF 142:19-23; editor LF 6937:1.

**Assertion:** Electromagnetism and gravity are the two components of one eigenvalue with different complement topologies.

**Premises:** Actions, state representations and topology-to-observable maps.

**Assessment — unproved_unification:** The eigenvalue calculation does not establish Maxwell or gravitational dynamics, physical polarizations or the proposed knot assignments.

**Repair and cost:** Construct the coupled action and observable maps and recover the required dynamics.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_su4_quotient

**Source:** PDF 142:24-26; editor LF 6942:1.

**Assertion:** The standard homogeneous quotient SU4/SU3 is S7.

**Premises:** Standard block inclusion and transitive unit-vector action.

**Assessment — standard_homogeneous_identification:** The homogeneous identification is available; identifying its modes with physical gluons is additional.

**Repair and cost:** State the subgroup and action, then derive the physical field representation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_gluon_identification

**Source:** PDF 142:25-26; editor LF 6943:1.

**Assertion:** Color-carrying gluons are connection modes on this S7 shell.

**Premises:** A field-to-Standard-Model representation map.

**Assessment — supplied_physical_model:** The quotient alone does not identify gauge states or their dynamics.

**Repair and cost:** Construct the connection, color representation and physical observables.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_zero_threshold

**Source:** PDF 142:27-30; editor LF 6945:1.

**Assertion:** Absence of defects or symmetry breaking implies a zero spectral threshold and massless gluons.

**Premises:** A specified kinetic operator and a constructed zero eigenspace.

**Assessment — unproved_masslessness:** Absence of a proposed gap mechanism does not prove a zero mode. The later coexact three-form curl has first positive level four, so a different operator needs specification.

**Repair and cost:** Define the gluon kinetic operator and prove its zero modes.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_no_projected_knots

**Source:** PDF 142:31-32; editor LF 6949:1.

**Assertion:** Color modes cannot project to stable physical S3 knots.

**Premises:** A defined projection and stability criterion.

**Assessment — unproved_projection_claim:** Neither the required projection nor a dynamical stability test has yet been constructed.

**Repair and cost:** Define both maps and prove the claimed obstruction.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_confinement_statement

**Source:** PDF 142:33-38; editor LF 6951:1.

**Assertion:** Quotienting by color forces singlet knots and proves confinement.

**Premises:** Valid quotient map, invariant-state criterion and confining dynamics.

**Assessment — unproved_confinement:** The proof conflates a kinematical invariant projection with a dynamical confinement criterion and uses an incorrect standard quotient.

**Repair and cost:** Correct the quotient and separately prove an area law or other defined confinement criterion.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_reverse_projection

**Source:** PDF 142:39-40; editor LF 6957:1.

**Assertion:** The shell inclusion canonically induces a projection S7 to S3.

**Premises:** A selected retraction or fibration map.

**Assessment — unsupported_reverse_map:** An inclusion does not provide a canonical map in the reverse direction with the claimed fibers.

**Repair and cost:** Construct the actual map and state its additional choices.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_color_quotient_disk

**Source:** PDF 142:40-40; editor LF 6958:1.

**Assertion:** The standard quotient S7/SU3 is S3.

**Premises:** SU3 acting on C3 plus C by (z,w) to (Az,w).

**Assessment — false_standard_quotient:** The orbits are classified by w in the closed complex unit disk; interior fibers are transitive z-spheres and boundary fibers are points.

**Repair and cost:** Use the correct disk quotient or specify a different action and prove its quotient.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_nontrivial_rep_vector

**Source:** PDF 142:40-41; editor LF 6958:1.

**Assertion:** A vector in any nontrivial representation is moved by some group element.

**Premises:** Absence of a trivial summand or a nonzero irreducible nontrivial state.

**Assessment — missing_representation_hypothesis:** A nontrivial reducible representation can contain invariant vectors.

**Repair and cost:** State irreducibility or explicitly require the vector to have no invariant component.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_haar_projection

**Source:** PDF 142:41-42; editor LF 6959:1.

**Assertion:** The displayed pull-push operation is Haar averaging onto invariants.

**Premises:** Defined quotient, bundle maps, invariant measure and continuous representation.

**Assessment — conditional_projection_with_undefined_maps:** Haar averaging is a standard invariant projection, but the printed pull-push equality requires definitions and compatibility.

**Repair and cost:** Define the maps and measure and prove the equality.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_haar_annihilation

**Source:** PDF 142:43-44; editor LF 6961:1.

**Assertion:** Haar averaging annihilates every state transforming in a nontrivial representation.

**Premises:** No invariant component.

**Assessment — false_for_reducible_representations:** A state with both trivial and nontrivial components is noninvariant but retains its trivial component under averaging.

**Repair and cost:** Restrict to a representation with no invariants and prove that condition.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_stable_singlets

**Source:** PDF 142:44-45; editor LF 6962:1.

**Assertion:** Only singlets produce stable knot types on S3.

**Premises:** Physical stability and knot maps.

**Assessment — unproved_dynamical_claim:** Being invariant does not establish a stable particle or knot, and the target quotient is not defined as claimed.

**Repair and cost:** Supply the physical map and stability dynamics.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_confinement_future

**Source:** PDF 143:3-4; editor LF 6969:1.

**Assertion:** The confinement mechanism and area-law connection are left to future work.

**Premises:** Distinction between singlet projection and confinement.

**Assessment — acknowledged_open_obligation:** This explicit open item is incompatible with treating the preceding proposition as a completed dynamical confinement proof.

**Repair and cost:** Relabel the proposition as a conditional kinematical proposal until dynamics is established.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_cross_sector

**Source:** PDF 143:5-9; editor LF 6971:1.

**Assertion:** The proof summary establishes cross-sector interaction exactly by group noncommutativity.

**Premises:** Section 4.1 field and group quantifiers.

**Assessment — repeats_quantifier_gap:** Commuting groups force the cross bracket to vanish, but a particular pair of fields can commute even for a nonabelian group.

**Repair and cost:** Separate a universal algebra statement from the value on a particular field pair.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_hup

**Source:** PDF 143:10-12; editor LF 6976:1.

**Assertion:** The HUP is equivalent to a nontrivial field and compactness forces nonzero c1.

**Premises:** Prequantization, nondegenerate integral form and physical quantization map.

**Assessment — repeats_unpaid_equivalences:** The table does not close the earlier quantization and nontriviality hypotheses. The image shows i/hbar, which is retained in the correction record.

**Repair and cost:** State each direction and its hypotheses, with source-faithful normalization.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_horizontal

**Source:** PDF 143:13-15; editor LF 6979:1.

**Assertion:** Beltrami integral curves are horizontal lifts because contact and connection distributions coincide.

**Premises:** An identification of the chosen eigenflow with the horizontal distribution.

**Assessment — repeats_flow_obstruction:** The earlier review distinguishes contact/Reeb dynamics and connection horizontal lifts; the table gives no new argument.

**Repair and cost:** Prove the vector-field and distribution relation for the specified operator.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_frame

**Source:** PDF 143:16-18; editor LF 6982:1.

**Assertion:** Parallel transport identifies the frame bundle and potential bundle.

**Premises:** Proposition 4 and its bundle/action identifications.

**Assessment — prior_argument_not_closed:** The cited proposition and its equivariance assumptions must support this specific bundle identification.

**Repair and cost:** Retain the previous review obligations and complete its atomic mapping.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_decomposition

**Source:** PDF 143:19-21; editor LF 6985:1.

**Assertion:** SU(n) equivariance splits the tangential projection into S3 Beltrami levels.

**Premises:** Theorem 42 projection and intertwining hypotheses.

**Assessment — repeats_unproved_spectral_bridge:** The earlier projection and spectral intertwinings remain unproved.

**Repair and cost:** Construct the operators and prove the claimed intertwining.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_filtration

**Source:** PDF 143:22-23; editor LF 6988:1.

**Assertion:** The dominant fiber level yields a universal S3 knot filtration.

**Premises:** Theorem 43 and level-to-knot map.

**Assessment — repeats_unproved_filtration:** The source summary adds no proof of the geometric or knot classification map.

**Repair and cost:** Establish that map for all states under consideration.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_unique_knots

**Source:** PDF 143:24-26; editor LF 6990:1.

**Assertion:** Minimal level and rigidity force the unique torus knot T(2,k).

**Premises:** Theorem 44 and knot rigidity hypotheses.

**Assessment — repeats_false_uniqueness_route:** Earlier source review found the claimed rigidity and mode selection unsupported.

**Repair and cost:** Prove a valid classification with explicit restrictions.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_three_generations

**Source:** PDF 143:27-29; editor LF 6993:1.

**Assertion:** Only k=1,2,3 are integrable and higher levels are resonances.

**Premises:** Theorem 45 and the hyperbolic transition argument.

**Assessment — repeats_unproved_cutoff:** The source-reference cycle and unsupported dynamics remain; the table does not prove a generation cutoff.

**Repair and cost:** Supply a noncircular state-selection and stability proof.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_rigidity

**Source:** PDF 143:30-32; editor LF 6996:1.

**Assertion:** A fixed right weight at minimal level determines a one-dimensional torus-slope family.

**Premises:** Theorem 48 and representation multiplicity.

**Assessment — repeats_weight_rigidity_gap:** The earlier review distinguishes a fixed weight from a unique orbit or knot slope.

**Repair and cost:** Compute the actual weight eigenspace and prove the asserted orbit restriction.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_kam

**Source:** PDF 143:33-35; editor LF 6999:1.

**Assertion:** An eigenspace dimension count forces KAM destruction and Smale horseshoes at level four.

**Premises:** Theorem 50 and dynamical nondegeneracy hypotheses.

**Assessment — invalid_dimension_to_dynamics_inference:** A dimension count alone does not establish a perturbation, destroyed invariant tori or a horseshoe.

**Repair and cost:** Construct the flow and verify the required dynamical hypotheses.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_helicity3

**Source:** PDF 143:36-38; editor LF 7002:1.

**Assertion:** Hopf self-linking, Clifford geometry and the zeta determinant uniquely fix a on S3.

**Premises:** Theorem 51 normalization and determinant assertions.

**Assessment — repeats_coefficient_obstructions:** The earlier coefficient and phase-to-real-factor gaps remain.

**Repair and cost:** Repair the normalization and derive the actual coefficient.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_helicity5

**Source:** PDF 143:39-40; editor LF 7005:1.

**Assertion:** The same construction with inherited framing six uniquely fixes a5.

**Premises:** Theorem 56 and S5 determinant convention.

**Assessment — repeats_five_sphere_obstructions:** The earlier review records the global-action, operator-sign, zeta and coefficient defects.

**Repair and cost:** Correct the operator and normalization and recompute the coefficient.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_tridiagonal

**Source:** PDF 143:41-43; editor LF 7007:1.

**Assertion:** Contact orthogonality makes the quark mass matrix tridiagonal.

**Premises:** Theorem 59 and overlap selection rule.

**Assessment — continuation_reviewed_with_obstructions:** The pp.147-149 construction has a false curvature-weight shift, unequal form degrees in the matrix element and an unproved off-diagonal factor.

**Repair and cost:** Read the full proof and check every claimed vanishing overlap.

**Formal status:** Written assessment; full claim formalization pending.

**Continuation:** flavor_constants_pending_review.md.

## neutrino_summary_ckm

**Source:** PDF 143:44-46; editor LF 7010:1.

**Assertion:** S5 overlaps determine the Cabibbo angle and higher-generation mixing.

**Premises:** Theorem 60 and physical flavor basis.

**Assessment — continuation_reviewed_with_obstructions:** The pp.149-150 leading calculation drops an up-sector term larger than fifty quoted errors and does not derive the complete physical matrix or suppression factor.

**Repair and cost:** Audit the overlap calculation, normalization and basis choices.

**Formal status:** Written assessment; full claim formalization pending.

**Continuation:** flavor_constants_pending_review.md.

## neutrino_summary_cp

**Source:** PDF 143:47-49; editor LF 7013:1.

**Assertion:** Nonzero c1 forces a holonomy phase away from zero and pi and hence CP violation.

**Premises:** Theorem 61 and a rephasing-invariant CP observable.

**Assessment — forward_reference_pending_with_obligation:** A local or individual holonomy phase alone is not a physical rephasing-invariant CP criterion.

**Repair and cost:** Read the proof and construct the physical invariant.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_pmns

**Source:** PDF 143:50-52; editor LF 7016:1.

**Assertion:** Cohomology of CP4 gives nearly maximal neutrino mixing.

**Premises:** Theorem 62 and normalized flavor/mass bases.

**Assessment — continuation_reviewed_with_obstructions:** Theorem 62 gives a hierarchy size heuristic, not the physical relative basis or overlap integrals needed for a PMNS prediction.

**Repair and cost:** Read the proof and derive the normalized overlap matrix.

**Formal status:** Written assessment; full claim formalization pending.

**Continuation:** flavor_constants_pending_review.md.

## neutrino_summary_sector_lemma

**Source:** PDF 143:53-55; editor LF 7019:1.

**Assertion:** Lens identification, the Nash-OConnor formula and Cheeger-Muller establish the sector determinant.

**Premises:** Sector Determinant Asymptotics on p.109 and its hypotheses.

**Assessment — repeats_determinant_gaps:** The summary repeats the fixed-weight/lens-quotient change and torsion specialization gaps. This Lemma 6 label is a table reference.

**Repair and cost:** Repair the spectral problem and theorem specialization; do not count the table label as a new lemma.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_factorization

**Source:** PDF 143:56-58; editor LF 7022:1.

**Assertion:** Cheeger-Muller and Poincare duality supply knot-complement factorization.

**Premises:** Lemma 7 on p.111 with boundary, metric and local-system data.

**Assessment — repeats_gluing_gaps:** The claimed scalar factorization does not follow without the reviewed boundary and determinant gluing hypotheses. The label is a table reference.

**Repair and cost:** Prove the required gluing statement and retain the label only as a reference.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_leptons

**Source:** PDF 143:59-61; editor LF 7025:1.

**Assertion:** The S3 partition function proves the charged-lepton masses.

**Premises:** Theorem 52 and all mass-map inputs.

**Assessment — repeats_unproved_mass_chain:** The previously assessed determinant, coefficient and physical mapping gaps remain.

**Repair and cost:** Repair each component and independently replay the full formula.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_bosons

**Source:** PDF 143:62-64; editor LF 7028:1.

**Assertion:** Torsion and Wilson-loop invariants prove the gauge-boson and Higgs masses.

**Premises:** Theorem 53 and physical operator map.

**Assessment — repeats_unproved_boson_chain:** The summary does not fix the earlier boundary, mass-factor and physical-observable gaps.

**Repair and cost:** Derive the actual operator spectrum and mass matching.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_quarks

**Source:** PDF 143:65-67; editor LF 7031:1.

**Assertion:** The S5 partition function, parity splitting and knot torsion prove quark masses.

**Premises:** Theorem 55 and valid two-form action.

**Assessment — repeats_quark_obstructions:** The zero global action, operator convention and torsion issues remain.

**Repair and cost:** Repair the variational and spectral model before quoting masses as derived.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_neutrinos

**Source:** PDF 143:68-72; editor LF 7034:1.

**Assertion:** The S9 L2 determinant and Clifford radius prove neutrino masses.

**Premises:** Theorem 57 and its preceding coefficient choices.

**Assessment — repeats_neutrino_obstructions:** The norm Hessian, statistics and exact coefficient replacement errors remain.

**Repair and cost:** Use a valid kinetic action and derive the mass formula.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.norm_squared_hessian, GaugeNeutrinoModeObstructions.printed_neutrino_prefactor_impossible.

## neutrino_summary_couplings

**Source:** PDF 143:73-74; editor LF 7039:1.

**Assertion:** Nonzero c1 fixes all gauge couplings through quantized holonomy and contact data.

**Premises:** Theorem 54 and physical coupling normalization.

**Assessment — repeats_topology_to_coupling_gap:** A characteristic class alone does not determine the continuous physical kinetic normalization.

**Repair and cost:** Derive the measured couplings from a normalized action.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_summary_oscillations

**Source:** PDF 143:75-76; editor LF 7041:1.

**Assertion:** Distinct S9 mass states and S3 flavor projections produce neutrino oscillation.

**Premises:** Section 8.24 mass/flavor map and unitary dynamics.

**Assessment — continuation_reviewed_with_obstructions:** The pp.151-152 probability formula is conditional on orthonormal bases, unitary propagation and an ultrarelativistic physical approximation; the projection does not establish those premises.

**Repair and cost:** Audit the later map and the resulting normalized transition probabilities.

**Formal status:** Written assessment; full claim formalization pending.

**Continuation:** flavor_constants_pending_review.md.

## neutrino_shell_photon

**Source:** PDF 144:3-5; editor LF 7049:1.

**Assertion:** The shell-assignment table places the photon on the S1 fiber as an unknotted U1 connection.

**Premises:** Corollary 5 and the physical photon map.

**Assessment — repeats_supplied_identification:** The bundle label does not derive the physical photon or its knot complement.

**Repair and cost:** Construct the field representation and observables.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_graviton

**Source:** PDF 144:6-6; editor LF 7052:1.

**Assertion:** The table places a figure-eight graviton on S1 by time reversal.

**Premises:** Theorem 58 and the rotational-knot argument.

**Assessment — repeats_failed_knot_inference:** The previous order-four argument does not force amphichirality or four crossings.

**Repair and cost:** Prove the actual spin-two state and knot assignment.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_leptons_bosons

**Source:** PDF 144:7-7; editor LF 7053:1.

**Assertion:** The table assigns leptons, W, Z and Higgs states to S3 coexact one-form knots.

**Premises:** Theorems 52 and 53 and physical mass maps.

**Assessment — repeats_unproved_particle_map:** The earlier mass and state-identification gaps remain.

**Repair and cost:** Construct the relevant states and normalized mass operators.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_quarks

**Source:** PDF 144:8-8; editor LF 7054:1.

**Assertion:** The S5 quotient forces SU3 and identifies color triplets with coexact two-forms.

**Premises:** A group reconstruction and color representation theorem.

**Assessment — unproved_force_and_representation:** A quotient description does not uniquely reconstruct the ambient group or the physical representation on the fields.

**Repair and cost:** State the group and representation hypotheses and prove the claimed uniqueness.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_gluons

**Source:** PDF 144:9-11; editor LF 7055:1.

**Assertion:** The table assigns massless confined gluons to S7.

**Premises:** Proposition 10 and a zero-threshold kinetic operator.

**Assessment — repeats_unproved_dynamics:** Neither a zero mode nor dynamical confinement has been established.

**Repair and cost:** Supply the operator spectrum and a confinement criterion.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_neutrinos

**Source:** PDF 144:12-14; editor LF 7058:1.

**Assertion:** The table assigns color-singlet, mass-suppressed neutrinos to S9 and mixing to CP4 cohomology.

**Premises:** Theorem 57, color restriction and the future mixing construction.

**Assessment — unproved_combined_identification:** The quotient and cohomology labels do not supply color content, physical masses or mixing angles by themselves.

**Repair and cost:** Derive the state restriction, mass operator and normalized flavor map.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_generation1

**Source:** PDF 144:15-15; editor LF 7061:1.

**Assertion:** Every first-level orbit is a fiber circle and gives generation one.

**Premises:** Theorem 45 and a universal orbit classification.

**Assessment — repeats_unproved_classification:** A representation level alone does not prove the asserted orbit and physical-generation equivalence.

**Repair and cost:** Classify the specified eigenflows and define the generation map.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_generation2

**Source:** PDF 144:16-16; editor LF 7062:1.

**Assertion:** Right weight two uniquely gives slope (2,2) and generation two.

**Premises:** Theorem 48 fixed-weight rigidity.

**Assessment — repeats_weight_uniqueness_gap:** The table adds no proof that one weight fixes a unique orbit slope.

**Repair and cost:** Compute the weight eigenspace and classify its orbits.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_generation3

**Source:** PDF 144:17-17; editor LF 7063:1.

**Assertion:** Right weight three uniquely gives the last integrable slope (2,3).

**Premises:** Theorem 48 and a dynamical cutoff.

**Assessment — repeats_unproved_integrability_cutoff:** Neither slope uniqueness nor the final integrable level follows from the stated weight alone.

**Repair and cost:** Prove both the orbit classification and cutoff.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_shell_no_generation4

**Source:** PDF 144:18-18; editor LF 7064:1.

**Assertion:** The fourth level has only resonances because its dimension exceeds the number of integrals.

**Premises:** Theorem 50 and dynamical hypotheses.

**Assessment — repeats_invalid_dimension_inference:** A dimension count does not show all fourth-level states are unstable resonances.

**Repair and cost:** Construct the dynamics and prove the required instability statement.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_moment_equals_torsion

**Source:** PDF 144:20-22; editor LF 7066:1.

**Assertion:** The charged-lepton magnetic moment is exactly fiber torsion evaluated at its Beltrami mode.

**Premises:** Physical magnetic-response observable.

**Assessment — supplied_observable_identification:** No external-field coupling, spin observable or energy-shift calculation identifies the geometric quantity with a magnetic moment.

**Repair and cost:** Define the observable and derive its response from the action.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_moment_chern_torsion

**Source:** PDF 144:22-23; editor LF 7068:1.

**Assertion:** Nonzero c1 gives the fiber torsion by Theorem 15.

**Premises:** Curvature-to-Cartan-torsion identification.

**Assessment — repeats_curvature_torsion_gap:** The cited characteristic class does not by itself establish the contorsion used here.

**Repair and cost:** Specify the connection and soldering data and derive the torsion statement.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_moment_determinant

**Source:** PDF 144:23-25; editor LF 7069:1.

**Assertion:** The sector determinant controls torsion and contributes the stated zeta values through analytic torsion.

**Premises:** Spectral, analytic-torsion and geometric-torsion identification.

**Assessment — unproved_bridge:** These are distinct invariants; one determinant does not identify them without the earlier unresolved hypotheses.

**Repair and cost:** Define the operators and prove the exact analytic-torsion combination and physical map.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_same_geometric_input

**Source:** PDF 144:25-28; editor LF 7071:1.

**Assertion:** Magnetic moments and masses follow from the same single geometric input.

**Premises:** All preceding observable and normalization maps.

**Assessment — overstated_determination:** Sharing names and coefficients does not derive either observable or eliminate the supplied choices.

**Repair and cost:** List the independent data and prove the common action calculation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_contorsion_form

**Source:** PDF 144:29-31; editor LF 7075:1.

**Assertion:** The Hopf fiber contorsion is alpha dtheta divided by 2pi.

**Premises:** A globally defined contorsion tensor and local trivializations.

**Assessment — supplied_form_with_global_obligation:** A U1 connection expression is not automatically a Cartan contorsion form; the angle and transition rules also need specification.

**Repair and cost:** Define contorsion, its bundle and global patching.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_alpha_forward

**Source:** PDF 144:31-31; editor LF 7077:1.

**Assertion:** The coupling alpha is derived from S9 spectral geometry in Theorem 66.

**Premises:** The actual Theorem 66 on p.155.

**Assessment — reviewed_with_obstructions:** The pp.155-156 argument has scale-homogeneity and SO(10)/Hopf symmetry obstructions, a wrong quotient sphere and unproved invariant exhaustion. Its numerical replay remains pending.

**Repair and cost:** Audit its physical identification and determinant normalization.

**Formal status:** Written assessment; full claim formalization pending.

**Continuation:** flavor_constants_pending_review.md.

## neutrino_g_phase_ratio

**Source:** PDF 144:32-36; editor LF 7078:1.

**Assertion:** The magnetic g factor is twice the dressed phase divided by the bare phase.

**Premises:** A derivation of a spin-dependent magnetic energy response.

**Assessment — definition_not_observable_derivation:** Equation 152 supplies a ratio but does not prove that it equals the measured gyromagnetic factor.

**Repair and cost:** Derive the external-field coupling and match the ratio to its observable.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_topology_g_shift

**Source:** PDF 144:36-38; editor LF 7082:1.

**Assertion:** Trivial c1 forces g=2 while nontrivial c1 forces g different from two.

**Premises:** A nonvanishing physical torsion-phase correction.

**Assessment — unproved_topological_implication:** A Chern class alone does not fix this response or prevent cancellation of its proposed correction.

**Repair and cost:** Prove the response map and the claimed nonvanishing under explicit hypotheses.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_universal_phase

**Source:** PDF 144:39-41; editor LF 7085:1.

**Assertion:** One universal phase contribution is identical for all charged leptons.

**Premises:** A common operator and universal coupling rule.

**Assessment — unproved_universality:** No calculation shows generation independence for the proposed determinant contribution.

**Repair and cost:** Define the operator family and prove this independence.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_mass_log_phase

**Source:** PDF 144:42-44; editor LF 7088:1.

**Assertion:** The mass-dependent phase is governed by log(mn/me) from helical holonomy.

**Premises:** A mass-to-eigenvalue and eigenvalue-to-holonomy relation.

**Assessment — unproved_logarithmic_law:** Neither the logarithm nor its coefficient is derived from a stated orbit calculation.

**Repair and cost:** Calculate the holonomy and its observable relation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_zeta_logdet

**Source:** PDF 144:45-48; editor LF 7091:1.

**Assertion:** On each shell log det-prime B equals minus the spectral zeta derivative at zero.

**Premises:** Admissible spectral cut or positive operator, omitted zero modes and meromorphic continuation.

**Assessment — conditional_definition:** The zeta-determinant relation is standard under these conventions; the signed curl spectrum and domain must be fixed.

**Repair and cost:** State the spectral cut, zero-mode treatment and continuation.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_analytic_torsion

**Source:** PDF 144:47-48; editor LF 7093:1.

**Assertion:** This single determinant contains the Ray-Singer analytic torsion that controls the fiber.

**Premises:** The alternating weighted Laplacian determinant combination.

**Assessment — unproved_torsion_identification:** Analytic torsion normally combines several form degrees; it is not automatically one unspecified curl determinant or Cartan torsion.

**Repair and cost:** Prove the precise reduction and keep the invariant meanings distinct.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_same_determinant_dressing

**Source:** PDF 145:3-4; editor LF 7100:1.

**Assertion:** The mass-generating determinant also dresses the bare torsion coupling.

**Premises:** A coupling-renormalization or response identity.

**Assessment — unproved_physical_bridge:** No calculation connects the mass determinant to this electromagnetic response.

**Repair and cost:** Derive both observables from a common normalized action.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_sequential_attenuation

**Source:** PDF 145:5-7; editor LF 7102:1.

**Assertion:** Four shell determinants sequentially produce exponential suppression factors.

**Premises:** A factorization of interacting shell contributions.

**Assessment — unproved_factorization:** Neither independent factors nor their attenuation signs follow merely from the shell hierarchy.

**Repair and cost:** Specify the interaction expansion and prove its factorization and signs.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s3_torsion_content

**Source:** PDF 145:8-9; editor LF 7105:1.

**Assertion:** The sector lemma fixes S3 torsion content to zeta3/(4pi squared).

**Premises:** The actual sector determinant and torsion identification.

**Assessment — repeats_unproved_spectral_identification:** The earlier lens and analytic-torsion argument does not establish this physical content.

**Repair and cost:** Repair the determinant problem and prove the identification.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_thirteen_windings

**Source:** PDF 145:9-11; editor LF 7106:1.

**Assertion:** Framing six gives thirteen generational windings from minus six to plus six.

**Premises:** A physical mode-counting rule.

**Assessment — unproved_mode_count:** The count of integers is elementary, but the earlier ladder was three positive generation sectors. No bridge selects this new thirteen-mode sum.

**Repair and cost:** Define the included modes and derive their weights and multiplicities.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s3_attenuation

**Source:** PDF 145:12-15; editor LF 7109:1.

**Assertion:** The S3 attenuation exponent is minus alpha zeta3 times thirteen divided by 4pi times six.

**Premises:** Determinant-to-coupling normalization.

**Assessment — uncomputed_exponent:** The displayed normalization is not obtained from the earlier zeta3/(4pi squared) content by a proved measure calculation.

**Repair and cost:** Derive the exponent and all pi and framing factors.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s5_sigma_collision

**Source:** PDF 145:16-17; editor LF 7113:1.

**Assertion:** The S5 torsion exponent is now zeta5/(4pi squared).

**Premises:** Consistency with the earlier sigma5 definition.

**Assessment — conflicting_symbol_definition:** Earlier pages used sigma5=zeta3/(16pi squared). A new invariant needs a distinct definition and a proved relation.

**Repair and cost:** Resolve the symbol collision and derive the coefficient from the chosen operator.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s5_order

**Source:** PDF 145:18-22; editor LF 7115:1.

**Assertion:** The S5 cross-shell effect first appears at order alpha squared with the stated exponential.

**Premises:** A perturbative interaction expansion.

**Assessment — unproved_order_and_coefficient:** The perturbative power and coefficient are asserted rather than calculated.

**Repair and cost:** Compute the interaction term and its remainder.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s7_operator

**Source:** PDF 145:23-25; editor LF 7120:1.

**Assertion:** The S7 contribution uses star-d on coexact three-forms with positive eigenvalues j at least four.

**Premises:** Unit round metric, self-adjoint curl convention and positive branch.

**Assessment — conditional_spectral_import:** This is the positive branch of the supplied curl problem; the negative branch and determinant convention must also be specified.

**Repair and cost:** State the full operator, branch and zero-mode conventions.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s7_multiplicity

**Source:** PDF 145:25-26; editor LF 7122:1.

**Assertion:** Each positive curl level has the displayed multiplicity with denominator eighteen.

**Premises:** A per-sign rather than absolute-spectrum count.

**Assessment — factor_two_branch_mismatch:** Bar Theorem 5.2 gives denominator thirty-six per sign. Eighteen counts both signs or an absolute spectrum, requiring a different determinant convention.

**Repair and cost:** Choose and consistently use one branch or the absolute operator.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s7_zeta_number

**Source:** PDF 145:27-27; editor LF 7124:1.

**Assertion:** The S7 zeta derivative equals positive 1.748452.

**Premises:** Specified branch, multiplicities and continuation.

**Assessment — numerical_replay_pending:** This number has not yet been independently evaluated with a fixed determinant convention.

**Repair and cost:** Compute an exact continuation and controlled numerical enclosure.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_ambient_count

**Source:** PDF 145:28-33; editor LF 7125:1.

**Assertion:** The ambient three-form representation in R8 has dimension choose(8,3)=56.

**Premises:** Exterior-power dimension formula.

**Assessment — checked_count_with_scope_limit:** The binomial arithmetic is checked; it counts ambient R8 three-forms.

**Repair and cost:** Keep the ambient representation separate from intrinsic or horizontal field components.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.ambient_and_tangent_three_form_counts.

## neutrino_coexact_components

**Source:** PDF 145:33-36; editor LF 7130:1.

**Assertion:** A coexact three-form on S7 has 56 independent components, fixing its framing.

**Premises:** Identification of ambient representations with intrinsic coexact fields.

**Assessment — wrong_component_identification:** Intrinsic three-form fibers have dimension choose(7,3)=35 and horizontal ones choose(6,3)=20; coexact eigenspaces have level-dependent dimensions.

**Repair and cost:** Specify the actual field bundle and derive the determinant normalization.

**Formal status:** Kernel checks cover the specified subclaim only; geometric and physical bridges remain open.

**Checked declarations:** GaugeNeutrinoModeObstructions.ambient_and_tangent_three_form_counts.

## neutrino_s7_attenuation

**Source:** PDF 145:36-39; editor LF 7133:1.

**Assertion:** The S7 determinant contributes at order alpha cubed with coefficient about 0.031222.

**Premises:** The derivative value, framing 56 and perturbative interaction order.

**Assessment — unproved_normalized_correction:** The division of supplied numbers is not a proof of the framing or perturbative power.

**Repair and cost:** Derive the interaction coefficient and independently replay the determinant value.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_hadronic_matching

**Source:** PDF 145:40-42; editor LF 7137:1.

**Assertion:** This S7 dressing is the topological counterpart of hadronic vacuum polarization.

**Premises:** A physical electromagnetic current correlator and matching calculation.

**Assessment — unproved_physical_matching:** Naming the gluon shell does not establish the hadronic contribution to a magnetic observable.

**Repair and cost:** Calculate and match the relevant correlator with stated approximation errors.

**Formal status:** Written assessment; full claim formalization pending.

## neutrino_s9_attenuation

**Source:** PDF 145:43-48; editor LF 7140:1.

**Assertion:** The S9 contribution begins at order alpha to the fourth with coefficient about 0.025853.

**Premises:** The supplied determinant, framing sixteen and perturbative order.

**Assessment — unproved_normalized_correction:** The same unverified spectral number and unexplained framing recur; the alpha power is not derived.

**Repair and cost:** Establish the determinant and interaction expansion before using the correction.

**Formal status:** Written assessment; full claim formalization pending.
