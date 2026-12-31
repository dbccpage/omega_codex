# Cosmology and worldlines: claim ledger

Provisional source assessments of PDF pp.166-175. Fragment assignment and dependency reconstruction do not certify semantic atomic completeness or full formalization. Read cosmology_worldline_pending_review.md for the connected argument and primary references.

## cw_hopf_chern

**Source:** PDF 166:3-5; editor LF 8150:1.

**Assertion:** The Hopf bundle has first Chern number one.

**Premises:** The chosen Hopf bundle, oriented projective line and sign convention.

**Assessment — correct_with_conventions:** The class is a generator up to sign; the number is a pairing with an oriented two-cycle, not with all eight-dimensional CP4.

**Repair price:** Specify the bundle class, cycle and orientation.

Written assessment; full claim formalization pending.

## cw_chern_breaks_time_reversal

**Source:** PDF 166:5-8; editor LF 8152:1.

**Assertion:** The nonzero Chern twist breaks time reversal topologically.

**Premises:** A defined time-reversal action on fields and bundle data.

**Assessment — missing_symmetry_argument:** The characteristic class alone supplies no clock, reversal map or evolving state.

**Repair price:** Define time reversal and prove which equation or state fails it.

Written assessment; full claim formalization pending.

## cw_block_time_coordinate

**Source:** PDF 166:9-9; editor LF 8156:1.

**Assertion:** The complex coordinate t1−i tau1 encodes all temporal moments.

**Premises:** A chart-independent physical interpretation of the coordinate.

**Assessment — supplied_interpretation:** The coordinate label does not derive a block-time interpretation.

**Repair price:** Define the event and clock maps, including chart changes.

Written assessment; full claim formalization pending.

## cw_cyclic_time_coordinate

**Source:** PDF 166:10-10; editor LF 8157:1.

**Assertion:** The coordinate t2−i tau2 encodes periodic or branching time.

**Premises:** A periodic identification or branching dynamics.

**Assessment — supplied_interpretation:** A complex coordinate alone implies neither periodicity nor branching.

**Repair price:** Specify the quotient or evolution that produces the claimed behavior.

Written assessment; full claim formalization pending.

## cw_phase_coordinate_role

**Source:** PDF 166:11-13; editor LF 8158:1.

**Assertion:** The third coordinate is a topological phase that drives temporal evolution.

**Premises:** Consistent coordinate labels and a phase-dependent evolution law.

**Assessment — undefined_coordinate_dynamics:** The next homogeneous list assigns the phase to the fifth coordinate, and no evolution law is supplied.

**Repair price:** Reconcile the labels and define invariant observables and their dynamics.

Written assessment; full claim formalization pending.

## cw_phase_directional_flow

**Source:** PDF 166:13-17; editor LF 8160:1.

**Assertion:** Interaction with the Hopf phase induces a directional scale-factor flow.

**Premises:** A gauge-invariant metric and a derived phase-clock relation.

**Assessment — unproved_dynamical_bridge:** The displayed scale factor is introduced without deriving its equations or temporal direction.

**Repair price:** Derive a metric evolution and initial data.

Written assessment; full claim formalization pending.

## cw_scale_ansatz

**Source:** PDF 166:16-17; editor LF 8163:1.

**Assertion:** The scale factor is a0 exp(H t1) cos(omega theta).

**Premises:** Values of a0,H,omega and the domain and evolution of theta.

**Assessment — supplied_ansatz:** The formula is stated, not obtained from the preceding topological data.

**Repair price:** Give the field equations and solve for the parameters and theta(t).

Written assessment; full claim formalization pending.

## cw_scale_phase_descent

**Source:** PDF 166:14-17; PDF 171:9-11; editor LF 8161:1.

**Assertion:** The displayed scale factor is a function of the circular fiber phase.

**Premises:** Representative independence under theta→theta+2 pi.

**Assessment — missing_integrality_condition:** For the displayed real cosine factor, descent to the circle requires integer omega; a metric depending only on its square has a weaker condition.

**Repair price:** State and prove the correct descent condition for the actual observable.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.cosine_descent_requires_integer`.

## cw_scale_gauge_invariance

**Source:** PDF 166:14-17; editor LF 8161:1.

**Assertion:** The fiber-phase-dependent scale factor describes the reduced geometry.

**Premises:** A physical phase reference or a scalar invariant under the fiber gauge action.

**Assessment — not_basic_as_written:** For omega=1 and nonzero a0, phases zero and pi/2 give different values.

**Repair price:** Define a physical relative phase or use a basic metric coefficient.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.scaleFactor_changes_under_fiber_phase`.

## cw_scale_nondegeneracy

**Source:** PDF 166:16-17; PDF 171:13-18; editor LF 8163:1.

**Assertion:** The cosine scale factor can describe a nonsingular cosmological bounce.

**Premises:** A nondegenerate metric through the proposed bounce.

**Assessment — metric_zero_obstruction:** At omega=1 and phase pi/2 the scale factor and spatial determinant vanish; changing its sign or taking its absolute value does not remove the zero.

**Repair price:** Construct and verify a nondegenerate extension and its field equations.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.scaleFactor_has_zero`, `GaugeCosmologyWorldlineObstructions.spatialMetric_determinant`, `GaugeCosmologyWorldlineObstructions.scale_zero_degenerates_metric`.

## cw_twist_parameters

**Source:** PDF 166:17-17; editor LF 8164:1.

**Assertion:** H and omega are fixed by the twist's energy and frequency.

**Premises:** An energy functional and a parameter calculation.

**Assessment — uncomputed_identification:** Neither quantity is calculated from bundle data.

**Repair price:** Define the energy and solve for H and omega with units.

Written assessment; full claim formalization pending.

## cw_spatial_subsphere

**Source:** PDF 166:18-24; editor LF 8165:1.

**Assertion:** Setting z3=z4=z5=0 gives a unit S3 in C5.

**Premises:** The unit-norm condition on the remaining two complex coordinates.

**Assessment — standard_subset_identification:** The displayed set is the standard unit sphere in C2; this does not supply a physical scale or evolution.

**Repair price:** Retain the valid embedding and name the metric and dynamical imports.

Written assessment; full claim formalization pending.

## cw_subsphere_expansion

**Source:** PDF 166:18-21; editor LF 8165:1.

**Assertion:** The embedded S3 is where phase-driven expansion principally occurs.

**Premises:** A selected spatial sector and its metric evolution.

**Assessment — missing_physical_selection:** The subset definition does not select a cosmological sector or an expanding solution.

**Repair price:** Derive sector selection and the evolving physical metric.

Written assessment; full claim formalization pending.

## cw_chern_selects_connection

**Source:** PDF 166:25-26; editor LF 8170:1.

**Assertion:** Chern number one defines the connection A=cos²(theta)dphi.

**Premises:** A connection-selection rule beyond the characteristic class.

**Assessment — connection_not_unique_from_class:** Connections on the same bundle can differ by a pulled-back one-form while retaining the Chern class.

**Repair price:** Supply the selection rule, action or geometric normalization.

Written assessment; full claim formalization pending.

## cw_local_curvature_derivative

**Source:** PDF 166:25-27; editor LF 8170:1.

**Assertion:** The local derivative of A is −sin(2 theta)dtheta wedge dphi.

**Premises:** A regular coordinate patch.

**Assessment — correct_local_calculation:** The differentiation is valid locally; it does not establish a global principal connection.

**Repair price:** Specify the patch and transition rules.

Written assessment; full claim formalization pending.

## cw_principal_connection_normalization

**Source:** PDF 166:25-29; editor LF 8170:1.

**Assertion:** The displayed A is the full U(1) connection on the total bundle.

**Premises:** The diagonal Hopf action in coordinates compatible with the printed S3 metric.

**Assessment — fails_generator_normalization:** On xi=partial_phi+partial_psi it gives cos²(theta), equal to 1/4 at pi/3, instead of one.

**Repair price:** Distinguish a base potential from the full connection and add the required fiber term.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.hopfConnection_reproduces_generator`, `GaugeCosmologyWorldlineObstructions.printedConnection_fails_generator`.

## cw_principal_curvature_horizontal

**Source:** PDF 166:27-30; editor LF 8172:1.

**Assertion:** The displayed F is the curvature of that total-bundle connection.

**Premises:** Curvature horizontality under the specified U(1) action.

**Assessment — fails_horizontality_in_displayed_coordinates:** F(xi,partial_theta)=1 at theta=pi/4 in the metric-compatible parametrization.

**Repair price:** Specify the intended angular coordinates and recompute the basic curvature.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.printedCurvature_not_horizontal`.

## cw_spatial_metric

**Source:** PDF 166:28-29; editor LF 8173:1.

**Assertion:** The reduced spatial metric is a²(t1)(dtheta²+sin²(theta)dphi²+cos²(theta)dpsi²).

**Premises:** A physical scale a(t1), its nonvanishing, and regular angular charts.

**Assessment — conditional_round_metric:** It is the usual scaled S3 metric on regular charts; its physical scale and evolution remain supplied.

**Repair price:** Separate the geometric ansatz from the dynamical derivation.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.spatialMetric_determinant`.

## cw_curvature_restriction

**Source:** PDF 166:30-31; editor LF 8175:1.

**Assertion:** Restricting the connection to S3 at fixed time leaves a two-form F.

**Premises:** A defined inclusion and a globally valid connection or patched potential.

**Assessment — conditional_pullback_fact:** Pullback preserves form degree and commutes with exterior differentiation, but the actual global data are not specified.

**Repair price:** Define the inclusion and patch-compatible field.

Written assessment; full claim formalization pending.

## cw_stress_tensor_complete

**Source:** PDF 166:30-32; editor LF 8175:1.

**Assertion:** F_mu,rho F_nu^rho specifies the stress-energy contribution.

**Premises:** A chosen action, coupling, metric signature and metric variation.

**Assessment — incomplete_stress_tensor:** A Maxwell interpretation requires its metric trace term and normalization; the displayed expression is not the full tensor.

**Repair price:** Vary a specified action and retain all tensor terms.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.electric_maxwell_stress`.

## cw_stress_angular_scaling

**Source:** PDF 166:32-32; editor LF 8177:1.

**Assertion:** The stress scales as sin²(2 theta)/a⁴(t1).

**Premises:** The actual inverse metric and tensor components.

**Assessment — unsupported_component_independent_scaling:** Raising indices in the printed metric introduces additional angular factors; a scalar estimate does not specify every component.

**Repair price:** Calculate the contractions and identify the component or scalar being estimated.

Written assessment; full claim formalization pending.

## cw_twist_drives_expansion

**Source:** PDF 166:33-34; editor LF 8178:1.

**Assertion:** This stress confirms that the twist drives expansion and the time arrow.

**Premises:** An isotropic conserved effective source and its cosmological solution.

**Assessment — unproved_acceleration_inference:** The actual pure-electric Maxwell tensor is anisotropic and trace-free; an isotropic radiation interpretation with the standard no-Lambda acceleration law decelerates.

**Repair price:** Derive the effective equation of state and the term that causes acceleration.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.electric_stress_not_isotropic`, `GaugeCosmologyWorldlineObstructions.maxwell_stress_trace_zero`, `GaugeCosmologyWorldlineObstructions.radiation_acceleration_negative`.

## cw_torsion_action_degree

**Source:** PDF 166:35-40; editor LF 8180:1.

**Assertion:** The new twist action integrates e^a wedge T^b wedge F wedge chi_ab over S9.

**Premises:** Globally defined contracted forms with degrees 1,2,2,4.

**Assessment — degree_consistent_definition:** The degrees sum to nine; the expression still needs global and dynamical definitions.

**Repair price:** Specify the fields, patching, contraction and variational principle.

Written assessment; full claim formalization pending.

## cw_chi_four_form

**Source:** PDF 166:40-41; editor LF 8185:1.

**Assertion:** The four-form chi_ab encodes spin orientation or helicity density.

**Premises:** A definition, transformation law, units and field status for chi_ab.

**Assessment — undefined_new_field:** Its degree and description do not define a spin or helicity observable.

**Repair price:** Define chi_ab and state whether it is fixed, derived or varied.

Written assessment; full claim formalization pending.

## cw_torsion_action_dynamics

**Source:** PDF 166:35-43; editor LF 8180:1.

**Assertion:** The new action couples U(1) curvature to gravitational torsion and drives local curvature.

**Premises:** An explicit variation and compatibility with the earlier action.

**Assessment — missing_field_equations:** No resulting torsion-curvature equations are derived here.

**Repair price:** Perform the variation and reconcile the action with earlier terms.

Written assessment; full claim formalization pending.

## cw_inertial_torsion_minimum

**Source:** PDF 166:40-41; editor LF 8185:1.

**Assertion:** Inertial worldlines minimize torsion.

**Premises:** A torsion functional on curves and its extremal principle.

**Assessment — undefined_minimization:** Torsion is a connection property; the proposed curve functional is not given.

**Repair price:** Define the quantity minimized and derive its extremal curves.

Written assessment; full claim formalization pending.

## cw_acceleration_sources_torsion

**Source:** PDF 166:41-42; editor LF 8186:1.

**Assertion:** Accelerated configurations generate nonzero torsion.

**Premises:** A connection field equation tying acceleration to torsion.

**Assessment — false_without_added_dynamics:** Accelerated curves exist in flat torsion-free Minkowski geometry.

**Repair price:** Provide a source equation and explain why the standard counterexample is outside its assumptions.

Written assessment; full claim formalization pending.

## cw_spin_sources_torsion

**Source:** PDF 166:41-42; editor LF 8186:1.

**Assertion:** Spinning configurations generate nonzero gravitational torsion.

**Premises:** A specified theory and spin-current coupling.

**Assessment — conditional_physical_import:** Spin can source torsion in particular theories, not by bundle topology alone.

**Repair price:** Name and derive the spin-torsion equation.

Written assessment; full claim formalization pending.

## cw_helicity_phase_definition

**Source:** PDF 166:43-44; PDF 167:3-3; editor LF 8188:1.

**Assertion:** k=cos²(eta) phi+omega y is a helicity phase observable.

**Premises:** A chart-compatible gauge-invariant definition and units.

**Assessment — observable_not_defined_globally:** The local formula does not establish helicity or independence from angular representatives.

**Repair price:** Define the observable, domain, patches and physical measurement.

Written assessment; full claim formalization pending.

## cw_helicity_phase_descent

**Source:** PDF 166:44-44; PDF 167:3-3; editor LF 8189:1.

**Assertion:** The angular expression defines a single-valued phase.

**Premises:** Descent under phi→phi+2 pi.

**Assessment — phase_descent_obstruction:** At eta=pi/3 the shift in k is pi/2, so even exp(i k) changes.

**Repair price:** Use a correctly quantized weight or specify the additional local/reference structure.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeChargePhaseDescent.charge_descends_iff_integer`.

## cw_omega_acceleration_units

**Source:** PDF 167:3-4; editor LF 8195:1.

**Assertion:** omega=alpha/hbar is proportional to acceleration and multiplies y.

**Premises:** A definition of alpha and consistent dimensions.

**Assessment — units_and_symbol_ambiguous:** The passage does not specify the dimensions that make omega y a phase.

**Repair price:** Define alpha and derive the dimensionally consistent relation.

Written assessment; full claim formalization pending.

## cw_helicity_breaks_reversal

**Source:** PDF 167:4-5; editor LF 8196:1.

**Assertion:** The new observable breaks time reversal dynamically and topologically.

**Premises:** A well-defined observable and a reversal transformation.

**Assessment — missing_symmetry_test:** Neither the observable's global definition nor the reversal law is supplied.

**Repair price:** Define both and calculate the transformed quantity.

Written assessment; full claim formalization pending.

## cw_prediction_CMB_modulation

**Source:** PDF 167:6-7; editor LF 8198:1.

**Assertion:** The model predicts small periodic CMB modulations.

**Premises:** A perturbation spectrum, amplitude and observational model.

**Assessment — unquantified_prediction:** No amplitude, frequency or likelihood is calculated.

**Repair price:** Derive a falsifiable spectrum with parameters and uncertainties.

Written assessment; full claim formalization pending.

## cw_prediction_quantized_phase

**Source:** PDF 167:8-8; editor LF 8200:1.

**Assertion:** Fiber winding predicts quantized interferometric phase shifts.

**Premises:** A representation, connection holonomy and interferometer protocol.

**Assessment — quantization_bridge_missing:** Integer winding does not by itself quantize arbitrary connection holonomy.

**Repair price:** Compute the measured phase for a specified coupling and loop.

Written assessment; full claim formalization pending.

## cw_prediction_inflation_deviation

**Source:** PDF 167:9-9; editor LF 8201:1.

**Assertion:** Torsional torque produces departures from standard inflation.

**Premises:** A dynamical torsion model and a specified inflationary baseline.

**Assessment — unquantified_prediction:** Neither the torque equation nor a numerical difference is given.

**Repair price:** Derive a distinguishable observable and its regime.

Written assessment; full claim formalization pending.

## cw_topological_arrow_conclusion

**Source:** PDF 167:10-13; editor LF 8202:1.

**Assertion:** The Hopf structure yields a directional, testable cosmological flow.

**Premises:** All preceding connection, dynamics and observable bridges.

**Assessment — conclusion_not_established:** The ansatz and proposed signatures do not prove a time arrow or its quantitative consequences.

**Repair price:** Repair the connection and dynamics and calculate the stated tests.

Written assessment; full claim formalization pending.

## cw_earlier_field_space_derivation

**Source:** PDF 167:14-17; editor LF 8206:1.

**Assertion:** Earlier parts derived the field content from Hopf topology.

**Premises:** The earlier representation and physical-selection arguments.

**Assessment — prior_obligations_remain:** The earlier review records unproved representation and physical-identification bridges.

**Repair price:** Carry forward the earlier premise and proof limits rather than treating them as settled.

Written assessment; full claim formalization pending.

## cw_earlier_action_derivation

**Source:** PDF 167:15-16; editor LF 8207:1.

**Assertion:** Earlier parts derived the action from topology.

**Premises:** The earlier global-form, invariance and normalization arguments.

**Assessment — prior_obligations_remain:** The source's actions require additional geometric and dynamical choices already flagged in the review.

**Repair price:** Resolve the action's definitions, symmetries and uniqueness claims.

Written assessment; full claim formalization pending.

## cw_earlier_particle_derivation

**Source:** PDF 167:15-17; editor LF 8207:1.

**Assertion:** Earlier parts derived the particle spectrum.

**Premises:** The spectral realization, multiplicities and physical mass map.

**Assessment — prior_obligations_remain:** The spectral and mass claims retain the previously recorded gaps.

**Repair price:** Reuse the earlier claim ledger and repair its unresolved bridges.

Written assessment; full claim formalization pending.

## cw_cosmology_program

**Source:** PDF 167:16-20; editor LF 8208:1.

**Assertion:** The theory explains dark energy, dark matter, rotation curves, black holes and complex time.

**Premises:** The forthcoming concrete derivations and data comparisons.

**Assessment — program_not_yet_verified:** This introduces a later research program rather than proving its listed consequences.

**Repair price:** Read and audit each later derivation and quantitative comparison.

Written assessment; full claim formalization pending.

## cw_earlier_gravity_derivation

**Source:** PDF 167:18-20; editor LF 8210:1.

**Assertion:** Gravity was derived as intrinsic to the S3 shell.

**Premises:** A geometric-to-gravitational identification and effective equations.

**Assessment — prior_derivation_not_certified:** The earlier gravity claims are not established by merely identifying an S3 sector.

**Repair price:** Retain their assumptions and supply the Einstein-limit derivation.

Written assessment; full claim formalization pending.

## cw_gravity_topological_formulation

**Source:** PDF 167:20-24; editor LF 8212:1.

**Assertion:** Gravity operates as a metric-independent BF-type theory in nine and four dimensions.

**Premises:** A defined BF action, constraints, gauge symmetries and physical limit.

**Assessment — formulation_incomplete:** Naming a BF-type theory does not specify its degrees of freedom or equivalence to gravitational dynamics.

**Repair price:** State the action and constraints and derive the relevant effective equations.

Written assessment; full claim formalization pending.

## cw_freezing_reduction

**Source:** PDF 167:24-27; editor LF 8216:1.

**Assertion:** Fixing selected CP4 coordinates reduces S9 to S3 times real Euclidean time.

**Premises:** A global or patched reduction map and a consistent field ansatz.

**Assessment — reduction_map_missing:** Coordinate fixing does not establish the claimed global manifold or consistent reduced equations.

**Repair price:** Give the embedding or projection and check all omitted field equations.

Written assessment; full claim formalization pending.

## cw_atkinson_support

**Source:** PDF 167:26-27; editor LF 8218:1.

**Assertion:** Reference 220 supports the claimed Euclidean GR reduction.

**Premises:** A correctly identified theorem with matching hypotheses.

**Assessment — citation_mismatch:** The reference has incorrect volume/pages, and the checked opening of Atkinson treats a stationary mass with extra assumptions, not this S9 reduction.

**Repair price:** Correct the citation and state the precise result being imported.

Written assessment; full claim formalization pending.

## cw_CP4_all_events

**Source:** PDF 167:28-30; editor LF 8220:1.

**Assertion:** CP4 parameterizes a block of all possible events through the displayed homogeneous coordinates.

**Premises:** A physical event map respecting projective equivalence.

**Assessment — supplied_event_interpretation:** Homogeneous representatives alone do not define physical temporal and spatial coordinates.

**Repair price:** Define invariant observables and their chart transitions.

Written assessment; full claim formalization pending.

## cw_block_coordinate_dimensions

**Source:** PDF 167:31-31; editor LF 8223:1.

**Assertion:** The first complex coordinate provides two real temporal dimensions.

**Premises:** A chosen affine chart and a physical interpretation of its real components.

**Assessment — local_count_with_physical_import:** A complex affine coordinate has two real components; naming both temporal is additional input.

**Repair price:** Separate the dimension count from the physical identification.

Written assessment; full claim formalization pending.

## cw_cyclic_coordinate_dimensions

**Source:** PDF 167:32-32; editor LF 8224:1.

**Assertion:** The second complex coordinate provides two real cyclic-time dimensions.

**Premises:** A chosen chart and actual periodic identification or dynamics.

**Assessment — local_count_with_missing_periodicity:** Two real components do not imply cyclic evolution.

**Repair price:** Specify the period, quotient and physical clocks.

Written assessment; full claim formalization pending.

## cw_spatial_coordinate_count

**Source:** PDF 167:33-34; editor LF 8225:1.

**Assertion:** Two complex coordinates supply four real components encompassing three spatial directions.

**Premises:** A specified restriction or quotient selecting the physical three directions.

**Assessment — selection_and_labels_unclear:** The x,y,x'=z identification does not explain the omitted component or consistent coordinate names.

**Repair price:** Define the physical spatial map and all constraints.

Written assessment; full claim formalization pending.

## cw_fifth_phase_independent

**Source:** PDF 167:35-36; editor LF 8227:1.

**Assertion:** The fifth homogeneous coordinate exp(i alpha) adds a real topological phase dimension to CP4.

**Premises:** Independence after projective identification.

**Assessment — redundant_chart_parameter:** On the fifth-coordinate-nonzero chart the common phase can be absorbed into the other coordinates; it does not add a ninth dimension.

**Repair price:** Use four affine complex coordinates and state what additional fiber variable belongs to S9.

Written assessment; full claim formalization pending.

## cw_fifth_coordinate_globality

**Source:** PDF 167:29-36; editor LF 8221:1.

**Assertion:** The displayed unit-modulus fifth coordinate describes the whole projective base.

**Premises:** Coverage of the fifth-coordinate-zero hyperplane and chart gluing.

**Assessment — single_chart_only:** A unit-modulus fifth entry cannot represent projective points with fifth coordinate zero.

**Repair price:** Supply the remaining charts and transition maps.

Written assessment; full claim formalization pending.

## cw_complex_time_product_dimension

**Source:** PDF 167:37-41; PDF 168:24-27; editor LF 8229:1.

**Assertion:** S3 times complex time is a four-dimensional spacetime.

**Premises:** Real versus complex dimension counted consistently.

**Assessment — wrong_real_dimension:** S3 times C has real dimension five; S3 times R has real dimension four.

**Repair price:** State the extra restriction or quotient and its physical cost.

Written assessment; full claim formalization pending.

## cw_real_time_product

**Source:** PDF 167:37-41; PDF 168:4-5; editor LF 8229:1.

**Assertion:** Discarding imaginary time gives S3 times R as a four-dimensional description.

**Premises:** A justified restriction and a physical-time identification.

**Assessment — conditional_dimension_fact:** The product has the stated dimension, but the restriction and physical interpretation are supplied.

**Repair price:** Define the restriction and prove the retained dynamics.

Written assessment; full claim formalization pending.

## cw_punctured_R4_homotopy

**Source:** PDF 168:3-3; editor LF 8239:1.

**Assertion:** R4 minus the origin is homotopy equivalent to S3.

**Premises:** Standard polar-coordinate topology.

**Assessment — standard_mathematical_fact:** Radial retraction gives the equivalence; logarithmic radius also gives a product with R.

**Repair price:** Retain this fact without identifying the radial factor with proper time.

Written assessment; full claim formalization pending.

## cw_effective_truncation

**Source:** PDF 168:4-10; editor LF 8240:1.

**Assertion:** The reduction isolates lower-dimensional fields while preserving relevant information.

**Premises:** A concrete truncation ansatz and a preservation criterion.

**Assessment — unverified_consistent_truncation:** No calculation shows the omitted equations vanish or the relevant observables are preserved.

**Repair price:** Check the full equations on the ansatz and specify approximation errors.

Written assessment; full claim formalization pending.

## cw_not_physical_decoupling

**Source:** PDF 168:7-10; PDF 168:15-23; editor LF 8243:1.

**Assertion:** The procedure is a hierarchy of modes, not a conventional physical decoupling.

**Premises:** An explicit interpretation of the retained and higher modes.

**Assessment — qualification_to_preserve:** The paper explicitly limits its reduction claim; that does not establish consistency or dominance.

**Repair price:** Keep the qualification and separately prove the effective approximation.

Written assessment; full claim formalization pending.

## cw_frozen_symmetries

**Source:** PDF 168:11-14; editor LF 8247:1.

**Assertion:** Freezing coordinates preserves the S5-derived SU(3) and S9-derived Spin(10) and SO(10) content.

**Premises:** A retained-field ansatz closed under the claimed group actions.

**Assessment — symmetry_preservation_unproved:** Fixing a subset of coordinates need not preserve the full named actions.

**Repair price:** Give the actions, stabilizers and induced representations on the retained fields.

Written assessment; full claim formalization pending.

## cw_preferred_foliation

**Source:** PDF 168:17-20; editor LF 8253:1.

**Assertion:** S3 times R is a dynamically preferred foliation in S9.

**Premises:** A foliation construction and a dynamical selection mechanism.

**Assessment — geometry_and_selection_missing:** Neither the global foliation nor its preference is derived.

**Repair price:** Construct the leaves and prove the selection from specified equations.

Written assessment; full claim formalization pending.

## cw_lower_mode_dominance

**Source:** PDF 168:20-23; editor LF 8256:1.

**Assertion:** Lower-shell dynamics dominate observations while higher shells modulate curvature and torsion.

**Premises:** Quantitative scale separation and couplings.

**Assessment — unbounded_effective_claim:** No suppression estimate or error bound is given.

**Repair price:** Calculate higher-mode contributions and the domain of the approximation.

Written assessment; full claim formalization pending.

## cw_euclidean_compatibility

**Source:** PDF 168:24-30; editor LF 8260:1.

**Assertion:** The complex-time product is consistent with Euclidean GR.

**Premises:** A defined metric, field equations and relation to physical observables.

**Assessment — compatibility_not_demonstrated:** A product and a signature label do not establish the GR equations or their observables.

**Repair price:** Supply the metric and show the effective equations and continuation conditions.

Written assessment; full claim formalization pending.

## cw_real_subfoliation

**Source:** PDF 168:30-33; editor LF 8266:1.

**Assertion:** Restricting complex time to its real part gives a physical real subfoliation.

**Premises:** A globally compatible chart restriction and clock map.

**Assessment — local_restriction_needs_gluing:** The operation is chart-dependent unless compatible transition rules are specified.

**Repair price:** Construct the real structure or restricted atlas and derive its physical interpretation.

Written assessment; full claim formalization pending.

## cw_lorentzian_signature_supplied

**Source:** PDF 168:34-38; editor LF 8270:1.

**Assertion:** A Lorentzian metric is obtained by assigning a negative temporal norm.

**Premises:** An independently supplied Lorentzian metric and time orientation.

**Assessment — explicit_added_structure:** The source acknowledges this added sign choice; it is not a consequence of a positive round metric.

**Repair price:** Label the signature as a premise and verify the resulting dynamics.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.euclidean_pullback_nonnegative`, `GaugeCosmologyWorldlineObstructions.euclidean_pullback_cannot_be_lorentzian`.

## cw_S9_standard_model_sufficiency

**Source:** PDF 168:39-42; editor LF 8275:1.

**Assertion:** S9 is the outermost shell required by the Standard Model.

**Premises:** The earlier physical representation and sector-selection arguments.

**Assessment — physical_sufficiency_unproved:** The role of the Hopf hierarchy does not by itself establish exactly the Standard Model content.

**Repair price:** Resolve the earlier representation and selection claims.

Written assessment; full claim formalization pending.

## cw_topology_recovers_spacetime

**Source:** PDF 168:42-44; editor LF 8278:1.

**Assertion:** The full physical spacetime is recoverable from topology without a metric.

**Premises:** A reconstruction map for clocks, distances, causal structure and dynamics.

**Assessment — reconstruction_not_given:** Topological type alone does not provide the stated physical observables.

**Repair price:** Define and prove the proposed reconstruction, naming added structures.

Written assessment; full claim formalization pending.

## cw_round_metric_embedding

**Source:** PDF 168:44-47; PDF 169:3-7; editor LF 8280:1.

**Assertion:** The Euclidean embedding induces a round metric in spherical coordinates.

**Premises:** The unit embedding and regular angular charts.

**Assessment — standard_geometric_construction:** The stated embedding supplies a positive round metric; this is a metric choice beyond bare topology.

**Repair price:** State its normalization and chart domains.

Written assessment; full claim formalization pending.

## cw_round_metric_formula

**Source:** PDF 169:8-21; PDF 169:34-37; editor LF 8294:1.

**Assertion:** The nested sine formula is the unit round metric on S9.

**Premises:** The standard spherical parametrization on its regular chart.

**Assessment — standard_local_formula:** The displayed nested expression has the expected nine angular terms.

**Repair price:** Retain it with chart and radius conventions; do not infer Lorentzian signature.

Written assessment; full claim formalization pending.

## cw_polar_chart_boundaries

**Source:** PDF 169:5-7; editor LF 8291:1.

**Assertion:** The listed angle intervals form a coordinate basis everywhere.

**Premises:** Regular charts and endpoint identifications.

**Assessment — coordinate_degeneracy_requires_qualification:** The polar endpoints are not one regular coordinate chart; vanishing angular coefficients there are coordinate artifacts.

**Repair price:** Give an atlas and distinguish coordinate boundaries from physical metric zeros.

Written assessment; full claim formalization pending.

## cw_projective_coordinates_add_signature

**Source:** PDF 169:22-25; editor LF 8308:1.

**Assertion:** The CP4 coordinate labels add complex time and spatial structure to the round metric.

**Premises:** A physical interpretation and a map relating the two coordinate descriptions.

**Assessment — interpretation_not_metric_derivation:** Renaming homogeneous coordinates does not alter the induced positive metric or derive clock variables.

**Repair price:** Specify the map, chart transitions and additional metric choices.

Written assessment; full claim formalization pending.

## cw_diagonal_metric_components

**Source:** PDF 169:26-33; editor LF 8312:1.

**Assertion:** The diagonal entries are the successive products of squared sines.

**Premises:** The same spherical parametrization.

**Assessment — standard_component_expression:** The components match the nested round-metric ansatz on its regular chart.

**Repair price:** Keep the formula and its coordinate limits.

Written assessment; full claim formalization pending.

## cw_lorentzian_product_ansatz

**Source:** PDF 169:38-42; editor LF 8324:1.

**Assertion:** The displayed negative-time product metric has S3-like spatial slices.

**Premises:** A separately supplied Lorentzian product and regular spatial coordinates.

**Assessment — valid_local_ansatz:** The expression has one negative and three positive directions on the regular chart; no Einstein equation is solved by writing it down.

**Repair price:** State its scale, matter source and field equations.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.euclidean_pullback_cannot_be_lorentzian`.

## cw_chern_expansion_and_cycles

**Source:** PDF 169:43-51; editor LF 8329:1.

**Assertion:** Chern number one drives spatial expansion and temporal cyclicity.

**Premises:** An energy functional, evolution law and physical coordinate map.

**Assessment — topology_to_dynamics_gap:** The characteristic class and repeated coordinate labels do not determine a scale factor or cycle.

**Repair price:** Derive the proposed dynamics and its invariant observables.

Written assessment; full claim formalization pending.

## cw_compact_definition

**Source:** PDF 170:3-6; editor LF 8343:1.

**Assertion:** Compactness means every open cover has a finite subcover.

**Premises:** The usual topological definition.

**Assessment — standard_definition:** The definition is correct; a finite subcover need not be a strictly smaller cover.

**Repair price:** Use the definition with the relevant topology.

Written assessment; full claim formalization pending.

## cw_compact_not_small

**Source:** PDF 170:7-8; editor LF 8347:1.

**Assertion:** Compactness does not impose a small radius.

**Premises:** A distinction between topology and metric scale.

**Assessment — correct_distinction:** Scaling a compact metric domain does not destroy compactness.

**Repair price:** Retain the distinction and specify any physical radius separately.

Written assessment; full claim formalization pending.

## cw_compact_unbounded_projection

**Source:** PDF 170:8-10; editor LF 8348:1.

**Assertion:** A compact total domain can appear unbounded under projections or effective descriptions.

**Premises:** A specified map, domain and continuity condition.

**Assessment — requires_map_qualification:** A continuous map from an entire compact domain cannot surject onto R; unbounded charts omit points or change the mapping assumptions.

**Repair price:** State whether the description is a chart, nonclosed subset or noncontinuous effective map.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.compact_real_map_not_surjective`.

## cw_compact_discrete_finite

**Source:** PDF 170:10-10; editor LF 8350:1.

**Assertion:** A discrete topological domain is compact exactly when finite.

**Premises:** The discrete topology.

**Assessment — standard_topological_fact:** The singleton open cover gives the nontrivial direction.

**Repair price:** Retain the topology hypothesis.

Written assessment; full claim formalization pending.

## cw_infinite_compact_continuum

**Source:** PDF 170:11-12; editor LF 8351:1.

**Assertion:** A smooth continuum such as the Hopf total sphere can be infinite and compact.

**Premises:** Infinite means cardinality rather than unbounded metric extent.

**Assessment — standard_distinction:** A sphere has infinitely many points and is compact.

**Repair price:** Keep cardinality separate from physical extent.

Written assessment; full claim formalization pending.

## cw_all_submanifolds_expand

**Source:** PDF 170:13-16; editor LF 8353:1.

**Assertion:** S9 and all its submanifolds, including S3, expand dynamically.

**Premises:** A time-dependent metric and evolution for the selected submanifolds.

**Assessment — unproved_universal_expansion:** Neither bare topology nor one chosen scale factor proves expansion of every submanifold.

**Repair price:** Specify the evolving metric and which induced geometries expand.

Written assessment; full claim formalization pending.

## cw_pullback_stress_indices

**Source:** PDF 170:16-18; editor LF 8356:1.

**Assertion:** The curvature contraction shown equals a stress tensor.

**Premises:** Consistent free tensor indices and an action-derived stress tensor.

**Assessment — scalar_tensor_mismatch:** The right-hand side contracts both indices to a scalar while the left retains two free indices.

**Repair price:** Use the complete action-derived tensor and correct contractions.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.electric_maxwell_stress`.

## cw_pullback_nonvanishing

**Source:** PDF 170:18-20; editor LF 8358:1.

**Assertion:** Writing the pullback ensures a nonzero projection of internal curvature into spacetime.

**Premises:** The actual map and evaluation of its pulled-back two-form.

**Assessment — nonvanishing_not_automatic:** A nonzero form can have zero pullback, so the notation does not prove the claim.

**Repair price:** Define the map and exhibit a nonzero pulled-back component.

Written assessment; full claim formalization pending.

## cw_energy_drives_exponential

**Source:** PDF 170:21-24; editor LF 8361:1.

**Assertion:** The induced energy density drives a scale factor proportional to exp(f(t1)).

**Premises:** A conserved effective source and solved gravitational equations.

**Assessment — dynamical_solution_missing:** The ansatz is not derived from a specified stress tensor or field equation.

**Repair price:** Derive and solve the reduced cosmological equations.

Written assessment; full claim formalization pending.

## cw_euclidean_expanding_metric

**Source:** PDF 170:22-26; editor LF 8362:1.

**Assertion:** The positive-time scaled S3 metric describes an expanding observable universe.

**Premises:** A physical interpretation of Euclidean time and a continuation to observed dynamics.

**Assessment — supplied_euclidean_ansatz:** The metric is an ansatz with positive time sign; Lorentzian cosmological observables require an additional bridge.

**Repair price:** State the signature, continuation conditions and physical observables.

Written assessment; full claim formalization pending.

## cw_cyclic_component_oscillates

**Source:** PDF 170:24-25; editor LF 8364:1.

**Assertion:** The second complex time component adds oscillatory dynamics.

**Premises:** A coupling and evolution equation for that component.

**Assessment — oscillation_not_derived:** A complex label does not supply a dynamical period or amplitude.

**Repair price:** Derive the coupled equations and their oscillatory solutions.

Written assessment; full claim formalization pending.

## cw_topological_scalar_energy

**Source:** PDF 170:25-27; editor LF 8365:1.

**Assertion:** The curvature energy acts like a topological scalar field driving the scale factor.

**Premises:** A reduction to an isotropic effective scalar stress tensor.

**Assessment — effective_source_identification_missing:** A two-form source does not automatically have the stress of an inflationary scalar.

**Repair price:** Derive the effective field, equation of state and normalization.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.electric_stress_not_isotropic`, `GaugeCosmologyWorldlineObstructions.maxwell_stress_trace_zero`.

## cw_local_tdtheta_example

**Source:** PDF 170:27-28; editor LF 8367:1.

**Assertion:** A local potential proportional to t1 dtheta has curvature proportional to dt1 wedge dtheta.

**Premises:** A regular local chart and fixed proportionality coefficient.

**Assessment — correct_local_derivative:** The exterior derivative is correct locally; the ansatz differs from the earlier specified connection.

**Repair price:** State its patches and relation to the original bundle connection.

Written assessment; full claim formalization pending.

## cw_local_field_inflation

**Source:** PDF 170:27-32; editor LF 8367:1.

**Assertion:** The local curvature example produces exp(Ht1) expansion with H fixed by the twist.

**Premises:** A derived effective source and a solution for H.

**Assessment — inflationary_inference_unproved:** Nonzero local curvature does not establish de Sitter-like expansion or determine H.

**Repair price:** Solve the full reduced field equations and specify initial conditions.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.radiation_acceleration_negative`.

## cw_CMB_curvature_test

**Source:** PDF 170:30-32; editor LF 8370:1.

**Assertion:** The compact expanding model gives observable CMB curvature signatures.

**Premises:** A perturbation model, transfer functions and likelihood.

**Assessment — unquantified_observational_proposal:** No signature amplitude or parameter fit is supplied.

**Repair price:** Calculate observables and compare a stated data model.

Written assessment; full claim formalization pending.

## cw_horizon_sets_curvature_radius

**Source:** PDF 170:33-35; editor LF 8373:1.

**Assertion:** The observable-universe radius implies a similarly large S3 and parent S9 radius.

**Premises:** A relation among horizon size, curvature radius and parent metric scale.

**Assessment — radius_identifications_unproved:** These are different quantities and their relation depends on the metric and cosmological solution.

**Repair price:** Derive the relation instead of equating them by topology.

Written assessment; full claim formalization pending.

## cw_sphere_curvature_radius

**Source:** PDF 170:35-36; editor LF 8375:1.

**Assertion:** For a round sphere of radius r the sectional curvature is 1/r².

**Premises:** A round metric and the physical curvature-radius convention.

**Assessment — standard_metric_relation:** The relation is valid under the specified metric; it does not determine r.

**Repair price:** State the metric and distinguish sectional curvature from other curvature scalars.

Written assessment; full claim formalization pending.

## cw_curvature_units

**Source:** PDF 170:37-41; editor LF 8377:1.

**Assertion:** k/H0² equals the dimensionless quantity (c/(r H0))².

**Premises:** k measured in inverse square metres and H0 in inverse seconds.

**Assessment — missing_c_factor:** The SI dimensionless magnitude requires c² k/H0²; the printed middle expression restores c but surrounding equalities omit it.

**Repair price:** Use one unit convention and the correct FLRW curvature normalization.

Written assessment; full claim formalization pending.

## cw_hubble_value

**Source:** PDF 170:40-40; editor LF 8380:1.

**Assertion:** H0 is approximately 70 km/s/Mpc.

**Premises:** An illustrative empirical input and the parsec unit convention.

**Assessment — supplied_numerical_input:** The review uses this stated value exactly for a counterexample, not as a measurement or topological prediction.

**Repair price:** Identify the observational source and uncertainty in a physical fit.

Written assessment; full claim formalization pending.

## cw_radius_implies_flatness

**Source:** PDF 170:34-43; editor LF 8374:1.

**Assertion:** The stated r greater than roughly 10^26 m confirms a curvature magnitude far below one.

**Premises:** Interpreting the stated size estimate as a lower bound and using the source's H0.

**Assessment — counterexample_to_inference:** At r=10^26 m the corrected dimensionless ratio is strictly between 1.74 and 1.75; the bound alone does not imply 0.005.

**Repair price:** Impose and justify the stronger radius bound c/(H0 sqrt(0.005)).

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.curvature_at_stated_radius`, `GaugeCosmologyWorldlineObstructions.curvature_at_stated_radius_bounds`, `GaugeCosmologyWorldlineObstructions.radius_lower_bound_does_not_imply_flatness`.

## cw_planck_bound_scope

**Source:** PDF 170:41-43; editor LF 8381:1.

**Assertion:** The calculation agrees with a Planck bound |Omega_k|<0.005.

**Premises:** A specified cosmological model, data combination and confidence level.

**Assessment — comparison_not_established:** The model calculation fails for the stated lower-bound example, and Planck constraints depend on the likelihood and model.

**Repair price:** Use a dimensionally correct model prediction and a named observational constraint.

Written assessment; full claim formalization pending.

## cw_effectively_flat_conclusion

**Source:** PDF 170:42-43; editor LF 8382:1.

**Assertion:** The positive-curvature S3 appears effectively flat on observed scales.

**Premises:** A sufficiently large curvature radius and a quantitative observational comparison.

**Assessment — conditional_conclusion_unproved:** A larger radius could satisfy a small-curvature bound, but the preceding estimate does not establish it.

**Repair price:** Derive or fit a radius that satisfies the actual bound.

Written assessment; full claim formalization pending.

## cw_complex_circle_parametrization

**Source:** PDF 171:3-5; editor LF 8389:1.

**Assertion:** Writing the second time coordinate as R exp(−i theta) introduces cyclic dynamics.

**Premises:** Fixed radius or an actual phase evolution and a physical clock map.

**Assessment — parametrization_not_dynamics:** Polar notation alone does not make the coordinate execute a physical cycle.

**Repair price:** Specify R(t), theta(t) and their equations.

Written assessment; full claim formalization pending.

## cw_subbundle_bounce

**Source:** PDF 171:6-8; editor LF 8392:1.

**Assertion:** Subbundle structure enables cyclic or bouncing cosmology in lower sectors.

**Premises:** A nondegenerate metric and dynamical solutions on the chosen sector.

**Assessment — possibility_not_construction:** No bounce solution is constructed by naming a subbundle.

**Repair price:** Construct the reduced fields and prove a regular bounce.

Written assessment; full claim formalization pending.

## cw_phase_clock_coupling

**Source:** PDF 171:9-12; editor LF 8395:1.

**Assertion:** Fiber phase advance generates expansion and contraction during block time.

**Premises:** A defined relation between the circular phase and physical time.

**Assessment — phase_clock_relation_missing:** The source does not give theta(t); at fixed theta its scale factor is only exponential.

**Repair price:** Derive the phase-clock law and calculate the time-dependent extrema.

Written assessment; full claim formalization pending.

## cw_winding_stores_energy

**Source:** PDF 171:13-18; editor LF 8399:1.

**Assertion:** Fiber winding stores and releases energy that drives bounces.

**Premises:** A defined winding-dependent energy and a conservation or transfer law.

**Assessment — energy_mechanism_missing:** Topological winding is not itself a specified energy functional or release mechanism.

**Repair price:** Define energy, its conserved quantities and the coupling to the base dynamics.

Written assessment; full claim formalization pending.

## cw_cyclic_density_predictions

**Source:** PDF 171:19-20; editor LF 8405:1.

**Assertion:** The cyclic scale factor predicts periodic cosmological density fluctuations.

**Premises:** A density evolution and perturbation calculation.

**Assessment — unquantified_prediction:** No fluctuation spectrum or density-to-scale relation is calculated.

**Repair price:** Derive the perturbations, amplitudes and periods.

Written assessment; full claim formalization pending.

## cw_gravitational_wave_B_modes

**Source:** PDF 171:20-22; editor LF 8406:1.

**Assertion:** The oscillations could generate gravitational waves and CMB B modes distinguishing the model.

**Premises:** A tensor perturbation source and a comparison with other B-mode mechanisms.

**Assessment — proposal_requires_calculation:** The text offers a possibility, not a quantitative distinctive signal.

**Repair price:** Calculate the tensor spectrum and identify a discriminating observable.

Written assessment; full claim formalization pending.

## cw_CCC_common_nonsingularity

**Source:** PDF 171:23-27; editor LF 8409:1.

**Assertion:** Both the proposed theory and conformal cyclic cosmology describe nonsingular cyclic universes.

**Premises:** A precise meaning of nonsingularity and a regular solution in each model.

**Assessment — comparison_overstates_current_result:** The present cosine ansatz has metric zeros; conformal continuation does not prove its regularity.

**Repair price:** Define the regularity criterion and prove it for the proposed solution.

Written assessment; full claim formalization pending.

## cw_CCC_crossover

**Source:** PDF 171:28-29; editor LF 8414:1.

**Assertion:** CCC matches the future of an aeon to the next big bang by conformal rescaling.

**Premises:** The cited CCC proposal and its conformal-crossover assumptions.

**Assessment — fair_limited_description:** The cited opening describes successive expanding aeons, not ordinary contraction and bounce.

**Repair price:** Keep the limited analogy and state the CCC hypotheses separately.

Written assessment; full claim formalization pending.

## cw_CCC_Hawking_points

**Source:** PDF 171:29-31; editor LF 8415:1.

**Assertion:** CCC associates black-hole evaporation with proposed Hawking-point CMB imprints.

**Premises:** The cited mechanism and an independently assessed observational claim.

**Assessment — reported_proposal_not_verified_detection:** The primary paper makes this proposal; the present review has not verified its observational evidence.

**Repair price:** Distinguish the proposed mechanism from established detection.

Written assessment; full claim formalization pending.

## cw_orbital_dimension_threshold

**Source:** PDF 171:32-34; editor LF 8418:1.

**Assertion:** Higher-dimensional theories raise planetary-orbit stability concerns.

**Premises:** The dimension convention and the cited higher-dimensional central-force assumptions.

**Assessment — conditional_external_result:** The cited circular-orbit result concerns total spacetime dimension above four with a specified Gauss-law force, not every internal-dimension theory.

**Repair price:** State those assumptions and use a consistent spatial versus spacetime dimension.

Written assessment; full claim formalization pending.

## cw_orbital_instability_negligible

**Source:** PDF 171:34-35; editor LF 8420:1.

**Assertion:** Destabilization is negligible in this framework, as discussed in an appendix.

**Premises:** A derived effective potential and quantified corrections.

**Assessment — promised_calculation_not_located:** The asserted suppression has not been demonstrated in this passage; the targeted search did not locate the promised calculation.

**Repair price:** Locate the calculation, reproduce it and bound the corrections.

Written assessment; full claim formalization pending.

## cw_worldline_proper_time

**Source:** PDF 171:36-41; editor LF 8422:1.

**Assertion:** Particle and field worldlines are curves in S9 locally parameterized by proper time.

**Premises:** A physical trajectory rule and a metric or calibrated clock.

**Assessment — supplied_kinematic_model:** Curve language is meaningful, but proper time and the selected physical paths are additional structure.

**Repair price:** Define the trajectory selection and physical clock before invoking proper time.

Written assessment; full claim formalization pending.

## cw_worldline_fiber_at_point

**Source:** PDF 172:3-6; editor LF 8433:1.

**Assertion:** Every worldline point belongs to a fiber carrying a local cyclic parameter.

**Premises:** The bundle projection and a local trivialization.

**Assessment — standard_bundle_fact_with_interpretation:** Each point lies in one fiber, but identifying its phase with spin, a clock or a particle degree of freedom is additional input.

**Repair price:** Separate the bundle fact from each physical identification.

Written assessment; full claim formalization pending.

## cw_twist_forces_spiral

**Source:** PDF 172:7-11; editor LF 8437:1.

**Assertion:** The bundle twist forces worldlines to spiral forward through the base without closed loops.

**Premises:** A trajectory-selection law and a global temporal orientation.

**Assessment — topology_does_not_force_trajectory:** The actual Hopf bundle contains nonconstant closed fiber curves with constant base projection.

**Repair price:** Select nonvertical physical trajectories and derive their directed evolution.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.baseVector_norm`, `GaugeCosmologyWorldlineObstructions.fiberOrbit_norm`, `GaugeCosmologyWorldlineObstructions.baseVector_ne_zero`, `GaugeCosmologyWorldlineObstructions.fiberOrbit_ne_zero`, `GaugeCosmologyWorldlineObstructions.fiberOrbit_continuous`, `GaugeCosmologyWorldlineObstructions.fiberOrbit_closes`, `GaugeCosmologyWorldlineObstructions.fiberOrbit_nonconstant`, `GaugeCosmologyWorldlineObstructions.fiberOrbit_projective_constant`.

## cw_worldline_spans_events

**Source:** PDF 172:12-16; editor LF 8442:1.

**Assertion:** A proper-time path through S9 spans different events in CP4 while meeting cyclic fibers.

**Premises:** A nonconstant base trajectory and a lift with clock calibration.

**Assessment — conditional_lift_interpretation:** This can describe a nonvertical lifted curve, but it is not a consequence of fiber topology.

**Repair price:** Specify the base curve, connection lift and clock.

Written assessment; full claim formalization pending.

## cw_never_retraces_path

**Source:** PDF 172:16-20; editor LF 8446:1.

**Assertion:** The continuous twist ensures perpetual forward motion without retracing.

**Premises:** An admissibility condition that excludes closed or recurrent trajectories.

**Assessment — closed_fiber_counterexample:** The checked unit-circle orbit closes and has no globally strictly increasing real clock.

**Repair price:** Define the path restriction and prove its no-recurrence property.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.fiberOrbit_closes`, `GaugeCosmologyWorldlineObstructions.no_strictly_increasing_clock_on_closed_orbit`.

## cw_fibers_closed_phase_paths

**Source:** PDF 172:21-24; editor LF 8451:1.

**Assertion:** The S1 fibers are closed phase trajectories.

**Premises:** The standard principal-circle bundle structure.

**Assessment — correct_geometric_fact:** A Hopf fiber is a circle; this does not identify it with a physical spacetime trajectory.

**Repair price:** Retain the geometric fact and state the physical interpretation separately.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.fiberOrbit_closes`, `GaugeCosmologyWorldlineObstructions.fiberOrbit_nonconstant`.

## cw_oneform_integral_curves

**Source:** PDF 172:24-27; editor LF 8454:1.

**Assertion:** The connection one-form has integral curves that are the fibers.

**Premises:** A specified vector-field construction from the one-form.

**Assessment — missing_dual_or_reeb_structure:** Integral curves belong to vector fields; a one-form alone does not define a tangent vector field.

**Repair price:** Specify a metric dual or contact/Reeb construction and prove its fibers.

Written assessment; full claim formalization pending.

## cw_connection_vector_vertical

**Source:** PDF 172:25-27; editor LF 8455:1.

**Assertion:** The tangent vector field associated with A is everywhere vertical.

**Premises:** A chosen duality or contact structure and the correct connection.

**Assessment — specialized_property_unproved:** Verticality can hold for the standard round contact form's Reeb field, not for an arbitrary unnamed dual of A.

**Repair price:** Define the vector field and verify its relation to the Hopf generator.

Written assessment; full claim formalization pending.

## cw_fiber_is_worldline

**Source:** PDF 172:27-34; editor LF 8457:1.

**Assertion:** Each fiber is simultaneously a field line and a particle worldline.

**Premises:** A physical identification of a closed vertical orbit with a particle history.

**Assessment — constant_projection_obstruction:** A literal Hopf fiber projects to one CP4 point and cannot also traverse distinct base events.

**Repair price:** Distinguish internal phase orbits from nonvertical lifted particle histories.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.fiberOrbit_projective_constant`.

## cw_particle_field_unification

**Source:** PDF 172:29-33; editor LF 8459:1.

**Assertion:** Identifying fibers with worldlines unifies the particle and field descriptions.

**Premises:** A dynamical correspondence preserving observables.

**Assessment — interpretation_not_equivalence:** The geometric identification does not establish a map between physical states, equations or measurements.

**Repair price:** Construct the correspondence and prove the observables agree.

Written assessment; full claim formalization pending.

## cw_compact_fiber_quantizes_holonomy

**Source:** PDF 172:30-31; editor LF 8460:1.

**Assertion:** Compact S1 fibers enforce quantization through holonomy.

**Premises:** A specified connection, loop and representation.

**Assessment — holonomy_quantization_not_automatic:** Circle-valued holonomy can vary continuously; integer representation weights are a distinct fact.

**Repair price:** Specify the quantized quantity and derive its spectrum.

Written assessment; full claim formalization pending.

## cw_projection_explains_distinction

**Source:** PDF 172:31-34; editor LF 8461:1.

**Assertion:** The particle/field-line distinction appears only after projecting away the phase.

**Premises:** A map from the proposed unified states to both physical descriptions.

**Assessment — projection_bridge_missing:** Quotienting a fiber does not by itself produce two verified physical theories.

**Repair price:** Define the reduction maps and show what observables they retain.

Written assessment; full claim formalization pending.

## cw_fiber_linking_interactions

**Source:** PDF 172:35-35; editor LF 8465:1.

**Assertion:** Interactions are linkings and writhes of circle fibers in S9.

**Premises:** A dimension-appropriate invariant and an interaction rule.

**Assessment — ambient_dimension_and_geometry_missing:** Ordinary two-circle linking in S3 does not transfer unchanged to S9; writhe also needs geometric choices.

**Repair price:** Define the ambient invariant and derive its dynamical role.

Written assessment; full claim formalization pending.

## cw_collective_torsion_mass

**Source:** PDF 172:35-36; editor LF 8465:1.

**Assertion:** Collective fiber spectral invariants yield analytic torsion governing masses.

**Premises:** A defined operator, torsion invariant and physical mass map.

**Assessment — earlier_spectral_bridges_unresolved:** The assertion inherits the earlier operator, regularization and mass-identification gaps.

**Repair price:** Specify the spectral realization and reuse the earlier unresolved obligations.

Written assessment; full claim formalization pending.

## cw_relational_worldline_interpretation

**Source:** PDF 172:37-40; editor LF 8467:1.

**Assertion:** Worldlines may be interpreted as phase-coherent relations among fiber segments.

**Premises:** A defined relation and rule for comparing phases.

**Assessment — interpretive_proposal:** The source presents an interpretation; its admissibility and coherence predicates remain unspecified.

**Repair price:** Define the relational data and its physical observables.

Written assessment; full claim formalization pending.

## cw_relational_trajectory_emergence

**Source:** PDF 172:41-44; editor LF 8471:1.

**Assertion:** A coherent collection of fibers produces an emergent trajectory and proper time as change.

**Premises:** A reconstruction map and a calibrated clock relation.

**Assessment — reconstruction_not_given:** No map from fiber relations to a trajectory or proper-time measure is supplied.

**Repair price:** Construct the trajectory and clock and verify their properties.

Written assessment; full claim formalization pending.

## cw_bundle_selects_worldlines

**Source:** PDF 173:3-8; editor LF 8480:1.

**Assertion:** The Chern class and base geometry select all permitted worldlines without imposed dynamics.

**Premises:** A precise path predicate and a predictive rule.

**Assessment — selection_rule_missing:** The fixed ambient class does not select a unique path or distribution over paths.

**Repair price:** Define admissibility and the deterministic or probabilistic prediction rule.

Written assessment; full claim formalization pending.

## cw_relational_Fx_definition

**Source:** PDF 173:9-15; editor LF 8486:1.

**Assertion:** Fx consists of paths through x that satisfy c1=1.

**Premises:** A well-typed predicate on paths and a specified regularity class.

**Assessment — definition_incomplete:** c1 is a bundle class rather than an interval-valued path property; the notation also leaves path regularity unspecified.

**Repair price:** Define the path domain, pullback data and actual admissibility predicate.

Written assessment; full claim formalization pending.

## cw_path_chern_condition

**Source:** PDF 173:10-15; editor LF 8487:1.

**Assertion:** A path can satisfy the nonzero Chern constraint c1=1.

**Premises:** A degree-two cohomology class or pairing appropriate to the path domain.

**Assessment — characteristic_class_type_error:** A pullback to an interval has no nonzero degree-two Chern class; the ambient class instead has the same value for every path.

**Repair price:** Specify which bundle and two-cycle the condition concerns, and a separate path criterion.

Written assessment; full claim formalization pending.

## cw_ambient_chern_filters_paths

**Source:** PDF 173:15-17; editor LF 8490:19.

**Assertion:** Consistency with the ambient twist makes exactly the paths in Fx phase-coherent.

**Premises:** An independent coherence criterion beyond the ambient bundle class.

**Assessment — ambient_condition_does_not_filter:** If the clause only names the fixed ambient bundle, it is independent of the path and supplies no phase-coherence test.

**Repair price:** Define phase comparison and a nontrivial admissibility rule.

Written assessment; full claim formalization pending.

## cw_points_defined_relationally

**Source:** PDF 173:18-24; editor LF 8493:1.

**Assertion:** Points and the entire configuration are defined by coherent segments passing through them.

**Premises:** A reconstruction from relational data that does not presuppose the points.

**Assessment — interpretation_uses_existing_domain:** The displayed Fx definition already starts with x in S9; it does not reconstruct that domain from relations.

**Repair price:** State whether this is an interpretation or prove a reconstruction theorem.

Written assessment; full claim formalization pending.

## cw_path_topology_is_dynamics

**Source:** PDF 173:23-37; editor LF 8498:1.

**Assertion:** Topology alone generates motion exactly when a worldline is globally consistent.

**Premises:** A predictive selection or measure on the admissible paths.

**Assessment — admissibility_not_prediction:** A set of allowed histories alone does not determine rates, amplitudes, probabilities or a unique evolution.

**Repair price:** Specify the prediction rule and derive quantitative consequences.

Written assessment; full claim formalization pending.

## cw_no_variational_law_needed

**Source:** PDF 173:25-29; editor LF 8500:1.

**Assertion:** No metric, variational principle or local equation is needed for the theory.

**Premises:** A complete alternative specification of dynamics and observables.

**Assessment — alternative_specification_missing:** The claim is not supported by the undefined admissibility condition and must be reconciled with the earlier actions.

**Repair price:** Give the full alternative rule and explain the status of the earlier equations.

Written assessment; full claim formalization pending.

## cw_background_independence_complete

**Source:** PDF 173:30-37; editor LF 8505:1.

**Assertion:** The construction is already a complete background-independent theory.

**Premises:** A complete model, symmetry notion and predictive observables.

**Assessment — completion_claim_unestablished:** The path predicate and physical prediction rule are still unspecified.

**Repair price:** Define background independence and demonstrate a complete model with observables.

Written assessment; full claim formalization pending.

## cw_metric_slicing_optional

**Source:** PDF 173:38-41; editor LF 8513:1.

**Assertion:** The topological account makes a preferred metric, foliation and coordinate slicing unnecessary.

**Premises:** A completed topological dynamics and observable reconstruction.

**Assessment — conditional_corollary_unproved:** Its premise has not been established; coordinate freedom alone does not remove the need for physical clocks or causal structure.

**Repair price:** Prove the premise and reconstruct the observables that otherwise use a metric.

Written assessment; full claim formalization pending.

## cw_metricless_evolution

**Source:** PDF 173:42-42; editor LF 8517:1.

**Assertion:** Evolution can be defined here without a Euclidean or Lorentzian metric.

**Premises:** An explicit alternative evolution and clock definition.

**Assessment — possible_program_not_realized:** Metric-free mathematical dynamics are possible, but this passage does not define the claimed one.

**Repair price:** State the evolution maps or history rule and their composition properties.

Written assessment; full claim formalization pending.

## cw_global_admissibility_dynamics

**Source:** PDF 173:43-44; editor LF 8518:1.

**Assertion:** The global fibration fixes admissibility and thereby dynamics.

**Premises:** A defined path constraint and a rule extracting predictions.

**Assessment — restated_missing_bridge:** The corollary repeats rather than proves the missing selection and prediction steps.

**Repair price:** Define the constraint, prove its properties and derive observables.

Written assessment; full claim formalization pending.

## cw_single_cosmic_fiber

**Source:** PDF 174:3-8; editor LF 8525:1.

**Assertion:** The whole cosmic history is one continuously advancing S1-like spiral.

**Premises:** A specified curve or quotient and physical time map.

**Assessment — interpretation_not_defined:** An open helix and a closed circle have different global recurrence and compactness properties.

**Repair price:** Define the curve, its domain and the intended equivalence.

Written assessment; full claim formalization pending.

## cw_spiral_circle_equivalence

**Source:** PDF 174:9-12; editor LF 8531:1.

**Assertion:** The forward spiral is topologically equivalent to a circle and eventually closes in a Big Crunch.

**Premises:** A topology-preserving comparison and a dynamical cosmological solution.

**Assessment — equivalence_and_crunch_unproved:** A nonclosing helix is not a circle; closure itself does not derive a Big Crunch.

**Repair price:** Specify the topology and separately derive the closing cosmology.

Written assessment; full claim formalization pending.

## cw_many_particle_fibers

**Source:** PDF 174:13-18; editor LF 8535:1.

**Assertion:** Each particle worldline is an individual circular principal fiber tracing cosmic history.

**Premises:** A physical identification of particle histories with vertical fibers.

**Assessment — constant_base_projection_obstruction:** A literal principal fiber is closed and projects to one base event.

**Repair price:** Use a nonvertical history or explicitly separate an internal phase fiber from the physical worldline.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.fiberOrbit_projective_constant`.

## cw_fiber_closure_big_crunch

**Source:** PDF 174:16-18; editor LF 8538:1.

**Assertion:** Fiber closure supplies a natural Big-Crunch endpoint.

**Premises:** A metric evolution and physical singularity or continuation criterion.

**Assessment — dynamical_conclusion_missing:** Topological closure of an internal phase orbit does not determine cosmological contraction.

**Repair price:** Derive the metric solution and its endpoint behavior.

Written assessment; full claim formalization pending.

## cw_high_energy_fiber_fusion

**Source:** PDF 174:19-24; editor LF 8541:1.

**Assertion:** At Big-Bang fusion energies many fibers merge into one cosmic fiber.

**Premises:** A defined energy threshold, transition law and comparison map.

**Assessment — undefined_transition:** The energy scale and topology-changing or coarse-graining mechanism are not specified.

**Repair price:** Define the process and compute its threshold and conserved quantities.

Written assessment; full claim formalization pending.

## cw_single_multi_equivalence

**Source:** PDF 174:25-26; editor LF 8547:1.

**Assertion:** Single-fiber and multiple-fiber descriptions are dynamically and topologically equivalent.

**Premises:** Maps preserving the relevant topology, dynamics and observables.

**Assessment — equivalence_not_constructed:** Even two distinct compact fibers have a disconnected union, while the full total bundle is higher-dimensional; no claimed equivalence map is supplied.

**Repair price:** State the objects and maps, and identify any information lost under coarse-graining.

Written assessment; full claim formalization pending.

## cw_causal_criteria

**Source:** PDF 174:27-32; editor LF 8549:1.

**Assertion:** Admissibility, coherence, injectivity and orientation select physically causal worldlines.

**Premises:** A precise phase-coherence predicate and relational-consistency law.

**Assessment — causal_selection_unproved:** Orientation and non-self-intersection alone can hold for locally spacelike curves; unspecified admissibility may add restrictions but has not been shown to select causal ones.

**Repair price:** Define the full predicate and prove which curves it excludes.

Written assessment; full claim formalization pending.

## cw_emergent_causal_order

**Source:** PDF 174:32-39; editor LF 8554:1.

**Assertion:** Cyclic phase, proper time and base evolution generate a Lorentz-like causal order.

**Premises:** A physical event map, time orientation and relation with causal order axioms.

**Assessment — causal_order_not_derived:** The text names ingredients without a construction proving transitivity, causal exclusion or a Lorentzian limit.

**Repair price:** Construct the relation, prove the order properties appropriate to the model, and derive its local cones.

Written assessment; full claim formalization pending.

## cw_admissible_path_set

**Source:** PDF 174:40-42; editor LF 8562:1.

**Assertion:** P_p is the set of admissible worldlines starting at p in S9.

**Premises:** A path domain, regularity and fully specified admissibility predicate.

**Assessment — conditional_definition:** A starting-point path set is definable once the predicate is fixed; this definition alone adds no dynamics.

**Repair price:** Specify regularity, endpoint convention and the predicate.

Written assessment; full claim formalization pending.

## cw_cyclic_phase_monotonicity

**Source:** PDF 174:43-44; editor LF 8565:1.

**Assertion:** Admissible paths have monotonic or quasi-monotonic cyclic phase.

**Premises:** An ordered lift or local branch of the circle phase, and a definition of quasi-monotonicity.

**Assessment — order_on_circle_missing:** The circle has no supplied global linear order; a strictly increasing real clock cannot close on the phase orbit.

**Repair price:** Use lifted phase on a cover and state winding, chart transitions and allowed domains.

Kernel checks cover the stated mathematical subclaim only; the full physical assertion is not certified.

**Checked declarations:** `GaugeCosmologyWorldlineObstructions.no_strictly_increasing_clock_on_closed_orbit`.

## cw_path_injectivity_orientation

**Source:** PDF 174:45-45; editor LF 8567:1.

**Assertion:** Admissible paths must be non-self-intersecting and orientable.

**Premises:** Definition of path versus closed worldline, and the intended orientation.

**Assessment — supplied_constraint:** These conditions can be imposed, but may conflict with treating a periodically parametrized fiber as an injective R-path; they do not alone determine causal signature.

**Repair price:** Distinguish embedded circles from injective parametrizations and justify the restriction.

Written assessment; full claim formalization pending.

## cw_bundle_path_admissibility

**Source:** PDF 175:3-4; editor LF 8573:1.

**Assertion:** Worldlines must be globally consistent with the Hopf bundle.

**Premises:** A specified restriction beyond simply being a path in the total bundle.

**Assessment — predicate_underspecified:** Every total-bundle path projects to the base; consistency needs an additional mathematical condition to exclude any such path.

**Repair price:** Define horizontal, equivariant, charge or other restrictions explicitly.

Written assessment; full claim formalization pending.

## cw_gauge_path_constraints

**Source:** PDF 175:5-6; editor LF 8575:1.

**Assertion:** Anomaly cancellation, fiber twisting and conserved charges restrict individual worldlines.

**Premises:** Field content and anomaly polynomial, a twisting invariant, and dynamical conservation laws.

**Assessment — field_to_path_bridge_missing:** Anomaly cancellation is a condition on quantum field content and measure, not automatically a predicate on an isolated path.

**Repair price:** Give the field-to-path map and explicit equations for every listed constraint.

Written assessment; full claim formalization pending.

## cw_endpoint_reachability

**Source:** PDF 175:7-12; editor LF 8577:1.

**Assertion:** C(p) consists of endpoints of paths in P_p obeying the Phi condition.

**Premises:** A well-defined path set and Boolean admissibility condition.

**Assessment — conditional_reachability_definition:** This defines reachability after missing data are supplied. Such a set is not automatically a null cone; timelike future, causal future and their boundaries differ.

**Repair price:** Define the endpoint relation and identify whether the intended object is a future set or its boundary.

Written assessment; full claim formalization pending.

## cw_Phi_functional

**Source:** PDF 175:13-14; editor LF 8581:1.

**Assertion:** Phi encodes phase coherence and topological admissibility through a phase, action or connection condition.

**Premises:** A chosen functional, codomain and acceptance criterion.

**Assessment — functional_not_specified:** The alternatives are mathematically different and no formula or threshold fixes the claimed set.

**Repair price:** Choose Phi, its transformation law and the exact admissibility test.

Written assessment; full claim formalization pending.

## cw_metricless_lightcone

**Source:** PDF 175:15-16; editor LF 8583:1.

**Assertion:** The endpoint construction derives a topological lightcone without Lorentzian data.

**Premises:** Proof that the completed predicate yields local cone geometry and finite propagation.

**Assessment — cone_geometry_unproved:** A reachability definition does not establish cone dimension, convexity, characteristic speed or causal signature.

**Repair price:** Derive the local geometry and propagation properties from specified dynamics.

Written assessment; full claim formalization pending.

## cw_GR_causal_limit

**Source:** PDF 175:17-17; editor LF 8585:1.

**Assertion:** In an appropriate limit the relational lightcone reproduces GR causal ordering.

**Premises:** An explicit family, limit parameter, event correspondence and convergence notion.

**Assessment — limit_not_specified:** No limit or comparison theorem is supplied in this passage.

**Repair price:** Specify and prove the limiting causal relation, including domain and error estimates.

Written assessment; full claim formalization pending.

## cw_effective_geodesics

**Source:** PDF 175:18-19; editor LF 8586:1.

**Assertion:** Admissible bundle worldlines correspond to effective geodesics.

**Premises:** A projected connection or metric and an equation selecting geodesics.

**Assessment — equation_of_motion_missing:** Bundle admissibility by itself is weaker than the geodesic differential equation.

**Repair price:** Derive the projected equation and identify its metric/connection, parametrization and force terms.

Written assessment; full claim formalization pending.

## cw_GR_observables_emerge

**Source:** PDF 175:20-21; editor LF 8588:1.

**Assertion:** Time dilation, lensing and horizons emerge from topological and phase constraints.

**Premises:** An operational clock, propagation law, observer geometry and boundary conditions.

**Assessment — observables_not_derived:** The pp.176-185 continuation has now been reviewed: the deviation formula has unresolved output types and parameters; the horizon construction needs a precise class domain and topology. Naming the observables and giving these formulas does not yet establish quantitative GR predictions.

**Repair price:** Define and derive each observable with its domain, metric and connection choices, limits and error bounds; address the specific obstructions recorded in the continuation review.

Written assessment; full claim formalization pending.

## cw_GR_empirical_limit

**Source:** PDF 175:22-23; editor LF 8590:1.

**Assertion:** The empirical predictions of GR are retained as a large-scale limit.

**Premises:** A completed dynamical model, scale map and quantitative agreement with tested observables.

**Assessment — empirical_equivalence_unestablished:** The preceding qualitative correspondence does not establish the full empirical claim.

**Repair price:** State a bounded list of predictions, derive their limits and compare errors with measurements.

Written assessment; full claim formalization pending.

## cw_gravity_as_phase_curvature

**Source:** PDF 175:24-30; editor LF 8592:1.

**Assertion:** Classical gravitational effects are manifestations of phase dynamics and principal-bundle curvature.

**Premises:** A map from the bundle fields to gravitational observables.

**Assessment — interpretation_requires_bridge:** The proposal is an interpretation until its fields, dynamics and observable map reproduce specified effects.

**Repair price:** Provide the bridge and distinguish supplied correspondence from derived behavior.

Written assessment; full claim formalization pending.

## cw_local_phase_global_notation

**Source:** PDF 175:31-33; editor LF 8599:1.

**Assertion:** Theta:S9→S1 denotes a local fiber coordinate.

**Premises:** A trivializing chart and equivariance under the circle action.

**Assessment — global_local_notation_conflict:** A local coordinate belongs on a bundle chart. A global equivariant phase coordinate of this kind would trivialize the nontrivial Hopf bundle.

**Repair price:** Use local theta_i and transition functions, or a lifted phase along a chosen path.

Written assessment; full claim formalization pending.

## cw_proper_time_arc_length

**Source:** PDF 175:34-34; editor LF 8602:1.

**Assertion:** Proper time is an arc-length parameter along an admissible worldline.

**Premises:** A clock metric or equivalent norm with timelike convention.

**Assessment — metric_data_reintroduced:** Arc length is metric-dependent; a parameter named proper time has not thereby been physically calibrated.

**Repair price:** Supply the effective metric or operational clock law and justify the parameter.

Written assessment; full claim formalization pending.

## cw_connection_phase_rate

**Source:** PDF 175:35-41; editor LF 8603:1.

**Assertion:** The phase rate equals omega(dot gamma), as equation 183.

**Premises:** A local connection omega=dtheta+A_i dx^i and a path lift.

**Assessment — missing_base_connection_term:** In this local form omega(dot gamma)=dot theta+A_i dot x^i. The printed equality needs the base term to vanish or a different explicitly defined phase variable.

**Repair price:** Restore the base term and specify the gauge/lift, or prove the special condition used.

Written assessment; full claim formalization pending.

## cw_phase_velocity_vs_integral

**Source:** PDF 175:42-50; editor LF 8610:1.

**Assertion:** The difference of phase velocities is represented by the difference of connection integrals.

**Premises:** Intervals, path parametrizations and endpoint matching.

**Assessment — rate_integral_mismatch:** An integral gives accumulated phase, not an instantaneous velocity; the passage does not specify matching duration or normalization.

**Repair price:** Distinguish rates from integrated phases and define the comparison protocol.

Written assessment; full claim formalization pending.

## cw_open_path_phase_comparison

**Source:** PDF 175:44-50; editor LF 8612:1.

**Assertion:** The difference of connection integrals defines a comparable physical phase.

**Premises:** Specified bundle lifts or gauge-compatible base potentials and endpoint frames.

**Assessment — comparison_data_missing:** For base potentials an open-path gauge transformation adds endpoint terms; cancellation needs common endpoints or reference frames. A full-bundle integral requires specified lifts and transformations.

**Repair price:** State whether omega is a full connection or pulled-back potential and make the phase comparison gauge-invariant.

Written assessment; full claim formalization pending.

## cw_phase_time_calibration

**Source:** PDF 175:44-50; editor LF 8612:1.

**Assertion:** Delta t_dilation is proportional to the phase-integral difference in equation 184.

**Premises:** A dimensional proportionality factor and an operational clock model.

**Assessment — calibration_missing:** Dimensionless phase alone does not determine a time interval; a frequency or equivalent scale is missing.

**Repair price:** Derive the conversion factor and compare the resulting redshift with a specified GR limit.

Written assessment; full claim formalization pending.

## cw_mass_sources_bundle_curvature

**Source:** PDF 175:51-52; editor LF 8619:1.

**Assertion:** Massive objects introduce localized nonzero d omega.

**Premises:** A mass/source definition and field equation relating it to connection curvature.

**Assessment — source_equation_missing:** The canonical Hopf connection already has nonzero curvature; nonzero curvature alone does not identify localized mass.

**Repair price:** Give the background subtraction, source law and boundary conditions.

Written assessment; full claim formalization pending.

## cw_curvature_yields_time_dilation

**Source:** PDF 175:52-53; editor LF 8620:1.

**Assertion:** The resulting differential phase accumulation appears as classical time dilation.

**Premises:** A clock calibration, path comparison and controlled classical limit.

**Assessment — observable_limit_missing:** The pp.176-185 continuation and Table 7 have now been assessed. They still do not supply the required curvature-to-clock-rate calibration; later clock-bias formulas also need explicit physical inference conventions.

**Repair price:** Derive the clock-rate ratio and its weak-field limit, specifying the phase/time conversion and separating background expansion from inferred observables.

Written assessment; full claim formalization pending.

