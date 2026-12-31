# Black holes, regularity and continued cosmology: claim ledger

Provisional source assessments of PDF pp.186–195. Fragment coverage and dependency reconstruction do not certify semantic atomic completeness, physical validity or full formalization. Theorems 77–79 and the continuation of Remark 45 remain unreviewed. Read black_hole_regularity_pending_review.md for the connected argument and primary references.

## bh_oscillatory_ansatz

**Source:** PDF 186:3-9; editor LF 9062:1.

**Assertion:** Higher-shell modes yield f(z)=1+epsilon cos(alpha log(1+z)+phi).

**Premises:** A derived mode coupling, redshift map and real z>-1.

**Assessment — supplied_ansatz:** The functional form is printed without its mode equation or parameter evaluation.

**Repair price:** Derive the function and its domain from the specified dynamics.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.oscillation_derivative`.

## bh_present_oscillation

**Source:** PDF 186:4-9; editor LF 9063:1.

**Assertion:** The oscillatory factor modifies the expansion law at the present epoch.

**Premises:** The printed ansatz evaluated at z=0.

**Assessment — checked_conditional_evaluation:** It gives f(0)=1+epsilon cos(phi), which need not equal one.

**Repair price:** State and enforce the present-epoch normalization.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.oscillation_at_zero`.

## bh_oscillation_positivity

**Source:** PDF 186:4-9; editor LF 9063:1.

**Assertion:** The modulation is used in a real cosmological expansion law.

**Premises:** A bound on epsilon and a domain on which H squared is nonnegative.

**Assessment — additional_admissibility_needed:** The sufficient condition |epsilon|<1 makes this factor positive; arbitrary amplitudes lack that guarantee.

**Repair price:** Specify admissible parameters and verify the full expansion expression.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.oscillation_positive`.

## bh_oscillation_parameters

**Source:** PDF 186:9-9; editor LF 9068:1.

**Assertion:** Amplitude and phase are determined by Chern–Simons invariants and knot signatures.

**Premises:** Explicit maps from invariants to epsilon, alpha and phi.

**Assessment — parameters_not_evaluated:** No values, units or normalization map are supplied here.

**Repair price:** Evaluate the parameters from independently specified data.

Written assessment; full claim formalization pending.

## bh_single_expansion_mechanism

**Source:** PDF 186:10-11; editor LF 9069:1.

**Assertion:** The same torsional dynamics explain inflation and late acceleration.

**Premises:** A dynamical solution over both regimes with an exit and observational calibration.

**Assessment — unified_mechanism_not_derived:** An oscillatory factor alone supplies neither the early solution nor its graceful exit.

**Repair price:** Derive both regimes and their transition.

Written assessment; full claim formalization pending.

## bh_Hubble_tension_resolution

**Source:** PDF 186:11-13; editor LF 9070:1.

**Assertion:** Redshift-dependent effective H(z) resolves the H0 tension.

**Premises:** An inference model connecting each measurement to the same present H0.

**Assessment — inference_bridge_missing:** Different H(z) values are expected even in ordinary expansion; this is not yet a comparison of inferred H0.

**Repair price:** Reanalyse both estimators with the proposed propagation and expansion laws.

Written assessment; full claim formalization pending.

## bh_no_terminal_fate

**Source:** PDF 186:14-17; editor LF 9073:1.

**Assertion:** The universe avoids heat death, recollapse and vacuum decay through eternal torsional cycling.

**Premises:** Global evolution, thermodynamic and vacuum-stability assumptions.

**Assessment — eternal_fate_not_established:** A modulation ansatz is not a proof of existence for all times or of entropy and decay behavior.

**Repair price:** Supply evolution and stability theorems for each excluded fate.

Written assessment; full claim formalization pending.

## bh_breathing_phases

**Source:** PDF 186:18-19; editor LF 9077:1.

**Assertion:** Rapid expansion alternates with slower stabilization as torsional pressure relaxes.

**Premises:** A pressure evolution law and a definition of each phase.

**Assessment — phase_description_only:** Slower expansion need not be contraction or a dynamical cycle.

**Repair price:** Calculate scale factor and pressure through a complete cycle.

Written assessment; full claim formalization pending.

## bh_indefinite_retuning

**Source:** PDF 186:20-23; editor LF 9079:1.

**Assertion:** Knot excitations continually retune nonidentical cycles and prevent entropy termination.

**Premises:** A transition law, state measure and entropy balance.

**Assessment — retuning_and_entropy_gap:** No transition probabilities or entropy law substantiate indefinite persistence.

**Repair price:** Define transitions and demonstrate long-time thermodynamic consistency.

Written assessment; full claim formalization pending.

## bh_cosmic_origin_summary

**Source:** PDF 186:24-29; editor LF 9083:1.

**Assertion:** A smooth topological transition replaces the singular origin and the universe has no absolute beginning or end.

**Premises:** A complete physical solution and time interpretation.

**Assessment — summary_exceeds_construction:** Bundle topology and the supplied ansatz do not establish temporal completeness.

**Repair price:** Construct the solution and prove its extension properties.

Written assessment; full claim formalization pending.

## bh_table11_scope

**Source:** PDF 186:30-33; editor LF 9089:1.

**Assertion:** Table 11 compares TUFT expansion parameters with Planck and SH0ES observations.

**Premises:** A dated observational model, covariance and prediction procedure.

**Assessment — comparison_metadata_incomplete:** The table supplies selected values without a likelihood or reproducible prediction calculation.

**Repair price:** Identify each dataset, model, uncertainty and derivation.

Written assessment; full claim formalization pending.

## bh_expansion_asymptotes

**Source:** PDF 186:34-42; editor LF 9093:1.

**Assertion:** Early a(t) behaves as t^(2/3) and late a(t) as exp(Ht), matching LCDM limits.

**Premises:** Matter domination for the power law and a constant late H regime.

**Assessment — regime_conditions_missing:** The early power is matter dominated, not a radiation or inflation solution; a nondecaying log oscillation need not approach constant H.

**Repair price:** Restrict the regimes and prove the claimed late limit.

Written assessment; full claim formalization pending.

## bh_Hubble_prediction

**Source:** PDF 186:43-46; editor LF 9102:1.

**Assertion:** TUFT predicts H0=69.5 plus or minus 1.0 km/s/Mpc.

**Premises:** An eigenvalue-to-time conversion and propagated uncertainty.

**Assessment — numerical_prediction_not_reproduced:** The table gives the number and error bar without their calculation.

**Repair price:** Supply source inputs, physical units and the uncertainty derivation.

Written assessment; full claim formalization pending.

## bh_Hubble_observation_inputs

**Source:** PDF 186:45-46; editor LF 9104:1.

**Assertion:** The table quotes Planck 67.4±0.5 and SH0ES 73.0±1.0.

**Premises:** These rounded values and their model-dependent statistical interpretation.

**Assessment — supplied_empirical_inputs:** These are observational inputs, not consequences of the geometry.

**Repair price:** Retain provenance and distinguish rounded inputs from a fitted likelihood.

Written assessment; full claim formalization pending.

## bh_Hubble_interval_comparison

**Source:** PDF 186:43-50; editor LF 9102:1.

**Assertion:** The TUFT value lies in the observational tension window.

**Premises:** The three printed symmetric intervals interpreted literally.

**Assessment — central_interpolation_not_joint_agreement:** The central value lies between the two quoted centers, but its printed interval overlaps neither interval.

**Repair price:** Use an explicit statistical comparison instead of equating interpolation with agreement.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.quoted_Hubble_intervals_disjoint`, `GaugeBlackHoleRegularityObstructions.quoted_Hubble_combined_variance_ratios`.

## bh_dark_energy_fraction

**Source:** PDF 186:51-53; editor LF 9110:1.

**Assertion:** Omega_Lambda=0.69 from a torsion phase agrees with 0.68±0.02.

**Premises:** A derived torsion density and the quoted observational interval.

**Assessment — arithmetic_agreement_not_derivation:** 0.69 lies in that supplied interval, but no invariant evaluation yields it here.

**Repair price:** Compute the density normalization and identify the observational constraint.

Written assessment; full claim formalization pending.

## bh_matter_fraction

**Source:** PDF 186:54-58; editor LF 9113:1.

**Assertion:** Omega_m=0.31 from topological holonomy agrees with 0.32±0.02.

**Premises:** A matter-density definition, topological calculation and the quoted interval.

**Assessment — arithmetic_agreement_not_derivation:** The interval comparison is elementary; the origin of 0.31 is not shown.

**Repair price:** Derive the physical matter density and its uncertainty.

Written assessment; full claim formalization pending.

## bh_density_sum

**Source:** PDF 186:51-58; editor LF 9110:1.

**Assertion:** The two printed density fractions sum to one.

**Premises:** The exact displayed decimal values.

**Assessment — checked_printed_arithmetic:** 31/100+69/100=1; this does not establish their physical origin.

**Repair price:** Keep the arithmetic separate from density derivations.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.printed_density_fractions_normalized`.

## bh_normalization_constraint

**Source:** PDF 186:4-9; editor LF 9063:1.

**Assertion:** The present expansion parameter remains H0 under the oscillatory correction.

**Premises:** Nonzero H0 and Omega_m+Omega_top=1 in the printed expansion law.

**Assessment — missing_normalization_condition:** H(0)^2=H0^2 additionally requires Omega_top epsilon cos(phi)=0.

**Repair price:** Impose that condition or renormalize the complete H(z) formula.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.expansion_normalization`, `GaugeBlackHoleRegularityObstructions.table_normalization_counterexample`.

## bh_Mach_history

**Source:** PDF 187:3-8; editor LF 9123:1.

**Assertion:** Machian inertia and Einstein's 1918 discussion motivate the framework.

**Premises:** Historical interpretation of reference 223.

**Assessment — historical_source_not_fully_audited:** A primary scan was located, but its complete text was not independently audited in this pass.

**Repair price:** Check the historical wording against the primary text.

Written assessment; full claim formalization pending.

## bh_GR_Mach_boundary

**Source:** PDF 187:9-12; editor LF 9129:1.

**Assertion:** GR does not uniquely determine local inertial frames from matter alone.

**Premises:** A precise Machian criterion and solution/boundary class.

**Assessment — criterion_requires_definition:** The passage does not distinguish gauge freedom, boundary data and genuine nonuniqueness.

**Repair price:** Define the criterion and exhibit the relevant GR solutions.

Written assessment; full claim formalization pending.

## bh_private_motivation

**Source:** PDF 187:13-16; editor LF 9133:1.

**Assertion:** A private conversation suggests complex time could resolve the Machian issue.

**Premises:** The author's report of reference 224.

**Assessment — reported_private_communication:** This motivates a proposal but provides no independently checkable derivation.

**Repair price:** Separate attribution from the mathematical argument.

Written assessment; full claim formalization pending.

## bh_holomorphic_all_times

**Source:** PDF 187:17-18; editor LF 9137:1.

**Assertion:** Complexified time makes all temporal relations enter holomorphically.

**Premises:** A complex structure, analytic field class and physical time map.

**Assessment — holomorphicity_assumed:** A complexified bundle does not automatically make every physical relation holomorphic.

**Repair price:** Specify functions, domains and analytic hypotheses.

Written assessment; full claim formalization pending.

## bh_inertial_global_embedding

**Source:** PDF 187:19-21; editor LF 9139:1.

**Assertion:** Resistance to acceleration is fixed by coherent embedding in total matter-energy across complex time.

**Premises:** An action or response law defining inertial mass.

**Assessment — inertia_map_missing:** A global consistency description does not calculate inertial response.

**Repair price:** Derive the local acceleration response from the global solution.

Written assessment; full claim formalization pending.

## bh_Machian_uniqueness

**Source:** PDF 187:22-26; editor LF 9142:1.

**Assertion:** Topology with holomorphic boundary data uniquely determines local inertia across all times.

**Premises:** A well-posed existence and uniqueness problem.

**Assessment — uniqueness_not_shown:** The construction still invokes boundary data and supplies no uniqueness theorem.

**Repair price:** State admissible data and prove existence, uniqueness and physical identification.

Written assessment; full claim formalization pending.

## bh_cosmology_comparison_scope

**Source:** PDF 187:27-31; editor LF 9147:1.

**Assertion:** The comparison will distinguish origins, inflation, expansion and H0 without fine tuning.

**Premises:** Specified comparison models and a parameter-counting convention.

**Assessment — comparison_promises_unproved:** The subsequent table needs derivations and fair model-dependent comparison.

**Repair price:** Define the model classes and evaluate their assumptions consistently.

Written assessment; full claim formalization pending.

## bh_table12_columns

**Source:** PDF 188:2-5; editor LF 9156:1.

**Assertion:** Table 12 compares TUFT, LCDM and scalar-field inflation.

**Premises:** The landscape table's visually checked columns.

**Assessment — layout_assessed_with_limits:** The running header shares a fragment with substantive column text and is retained in coverage.

**Repair price:** Preserve column associations; do not discard the mixed fragment as a header.

Written assessment; full claim formalization pending.

## bh_table_smooth_origin

**Source:** PDF 188:6-10; editor LF 9160:1.

**Assertion:** TUFT's Hopf coherence yields a smooth nonsingular origin.

**Premises:** A spacetime metric, field equations and a complete solution.

**Assessment — regular_origin_not_constructed:** A smooth bundle alone supplies no curvature or geodesic-completeness result.

**Repair price:** Construct and check the physical origin solution.

Written assessment; full claim formalization pending.

## bh_table_conventional_origin

**Source:** PDF 188:11-16; editor LF 9165:1.

**Assertion:** LCDM assumes a singular Big Bang and inflation leaves it intact.

**Premises:** A specified classical GR model and past extension assumptions.

**Assessment — comparison_needs_scope:** Classical extrapolation and specific inflation models must be distinguished from all possible completions.

**Repair price:** Restrict the comparison to stated models and domains.

Written assessment; full claim formalization pending.

## bh_table_inflation_exit

**Source:** PDF 188:17-23; editor LF 9171:1.

**Assertion:** A figure-eight graviton resonance produces exponential growth with a built-in graceful exit.

**Premises:** A mode identification, interaction and timed exit solution.

**Assessment — exit_not_derived:** No resonance equation or exit mechanism is given by the table.

**Repair price:** Derive growth, duration, exit and perturbations.

Written assessment; full claim formalization pending.

## bh_table_scalar_finetuning

**Source:** PDF 188:24-30; editor LF 9178:1.

**Assertion:** LCDM lacks inflation while scalar inflation is ad hoc and requires fine tuning.

**Premises:** A chosen inflation model and a quantitative fine-tuning criterion.

**Assessment — comparative_claim_overbroad:** Different models have different inputs; a qualitative label is not a parameter-sensitivity analysis.

**Repair price:** Name comparison models and measure their input sensitivity.

Written assessment; full claim formalization pending.

## bh_table_expansion_law

**Source:** PDF 188:31-38; editor LF 9185:1.

**Assertion:** H²=H0²[Omega_m(1+z)^3+Omega_top f(z)] with derived Omega_top.

**Premises:** A homogeneous expansion equation and evaluated coefficients.

**Assessment — expansion_law_supplied:** The formula's normalization and dynamical derivation remain open.

**Repair price:** Derive the equation and enforce the present-epoch condition.

Written assessment; full claim formalization pending.

## bh_table_LCDM_law

**Source:** PDF 188:39-46; editor LF 9193:1.

**Assertion:** LCDM uses H²=H0²[Omega_m(1+z)^3+Omega_Lambda].

**Premises:** A flat matter-plus-Lambda regime with neglected radiation.

**Assessment — conditional_comparison_formula:** The displayed simplification is not a full early-universe law.

**Repair price:** State flatness and the redshift regime; retain omitted components when needed.

Written assessment; full claim formalization pending.

## bh_table_inflaton_law

**Source:** PDF 188:47-52; editor LF 9201:1.

**Assertion:** Scalar-field expansion adds a potential-dependent Omega_phi(z).

**Premises:** A specified scalar action and its kinetic/potential evolution.

**Assessment — model_dependent_comparison:** The table does not supply a scalar model or compare its full background dynamics.

**Repair price:** Use a concrete scalar model and solve its evolution.

Written assessment; full claim formalization pending.

## bh_table_topological_acceleration

**Source:** PDF 188:53-58; editor LF 9207:1.

**Assertion:** Torsional pressure gives late acceleration without an external constant.

**Premises:** An effective stress tensor and calibrated amplitude.

**Assessment — pressure_to_acceleration_missing:** Naming torsional pressure does not fix its sign, units or magnitude.

**Repair price:** Derive the stress and solve the expansion equation.

Written assessment; full claim formalization pending.

## bh_table_conventional_dark_energy

**Source:** PDF 188:59-63; editor LF 9213:1.

**Assertion:** LCDM fits Lambda and inflation needs additional Lambda for late acceleration.

**Premises:** The specific conventional model family being compared.

**Assessment — comparison_requires_model_scope:** A blanket statement about all scalar models is unsupported by the table.

**Repair price:** State which models are included and count their parameters fairly.

Written assessment; full claim formalization pending.

## bh_table_Hubble_errorbars

**Source:** PDF 188:64-69; editor LF 9218:1.

**Assertion:** A fiber torsional eigenvalue predicts H0 within observational error bars and resolves the tension.

**Premises:** An evaluated eigenvalue, unit conversion and joint observational analysis.

**Assessment — printed_intervals_do_not_support_claim:** The table's three one-sigma intervals are disjoint as recorded in Table 11; a likelihood calculation is absent.

**Repair price:** Derive H0 and perform a consistent statistical comparison.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.quoted_Hubble_intervals_disjoint`.

## bh_table_conventional_Hubble

**Source:** PDF 188:70-76; editor LF 9224:1.

**Assertion:** Conventional models fit H0 and cannot reconcile its determinations.

**Premises:** Specified data, inference assumptions and model extensions.

**Assessment — comparison_not_a_demonstration:** No joint fit is performed for any model in this table.

**Repair price:** Compare likelihoods using stated data and matched nuisance assumptions.

Written assessment; full claim formalization pending.

## bh_table_eternal_fate

**Source:** PDF 188:77-80; editor LF 9231:1.

**Assertion:** TUFT has no heat death or collapse and cycles eternally.

**Premises:** Global dynamics and thermodynamic stability.

**Assessment — eternal_fate_repeated:** The table repeats the preceding unproved long-time claim.

**Repair price:** Supply complete evolution and entropy accounting.

Written assessment; full claim formalization pending.

## bh_table_other_fates

**Source:** PDF 188:81-87; editor LF 9235:1.

**Assertion:** LCDM and scalar models have parameter-dependent final fates.

**Premises:** Specified signs, matter contents and scalar potentials.

**Assessment — model_dependent_qualitative_statement:** The table gives no solutions and conflates qualitative fate with an absence of dynamics.

**Repair price:** State the model parameters and derive each listed fate.

Written assessment; full claim formalization pending.

## bh_table_unique_prediction_caption

**Source:** PDF 188:88-91; editor LF 9242:1.

**Assertion:** The caption says TUFT uniquely derives H0 while alternatives require fine tuning.

**Premises:** Verified caption text and comparative derivations.

**Assessment — caption_layout_limited_and_claim_unproved:** The final caption is clipped in the visible page, and the comparison lacks the claimed calculations.

**Repair price:** Repair the source layout and supply the derivations before asserting uniqueness.

Written assessment; full claim formalization pending.

## bh_cosmology_summary

**Source:** PDF 189:3-7; editor LF 9251:1.

**Assertion:** TUFT derives H0 and unifies inflation and acceleration without singularities or fine tuning.

**Premises:** All preceding dynamical, normalization and statistical bridges.

**Assessment — summary_exceeds_evidence:** The summary repeats unresolved component claims rather than proving them.

**Repair price:** Resolve the specific background, parameter and observational gaps.

Written assessment; full claim formalization pending.

## bh_Schwarzschild_import

**Source:** PDF 189:8-14; editor LF 9256:1.

**Assertion:** The static uncharged GR metric is the Schwarzschild expression in units c=1.

**Premises:** GR vacuum equations, positive mass and the coordinate domain.

**Assessment — supplied_standard_solution:** The metric is an imported reference solution, not derived by TUFT.

**Repair price:** State units, domain and the distinction between coordinates and invariants.

Written assessment; full claim formalization pending.

## bh_Kerr_import

**Source:** PDF 189:15-19; editor LF 9263:1.

**Assertion:** The rotating GR metric uses Sigma=r²+a²cos²(theta) and Delta=r²-2GMr+a².

**Premises:** GR Kerr solution, coordinate conventions and parameter restrictions.

**Assessment — supplied_standard_solution:** A rotating metric requires horizon and parameter conditions; not every a gives a black hole.

**Repair price:** State the mass-spin domain and coordinate limits.

Written assessment; full claim formalization pending.

## bh_GR_curvature_singularities

**Source:** PDF 189:20-22; editor LF 9268:1.

**Assertion:** Schwarzschild r=0 and Kerr Sigma=0 are curvature singularities.

**Premises:** The imported solutions and their nondegenerate parameter cases.

**Assessment — conditional_reference_fact:** Curvature singularities differ from removable horizon coordinate singularities; 'laws break down' needs interpretation.

**Repair price:** Use explicit curvature and extension criteria.

Written assessment; full claim formalization pending.

## bh_bundle_black_hole_model

**Source:** PDF 189:23-26; editor LF 9271:1.

**Assertion:** Worldline phases and black holes are modeled by S1→S9→CP4.

**Premises:** A map from bundle data to physical spacetime and observables.

**Assessment — supplied_model_identification:** The bundle does not itself identify a Lorentzian metric or a black-hole solution.

**Repair price:** Specify the reduction, physical metric and field configuration.

Written assessment; full claim formalization pending.

## bh_global_consistency_resolution

**Source:** PDF 189:26-29; editor LF 9274:1.

**Assertion:** Global cohomological consistency automatically resolves local torsional defects.

**Premises:** A theorem relating allowed classes to analytic regularity.

**Assessment — topology_to_regularity_gap:** Admissible cohomology does not by itself bound a metric's curvature.

**Repair price:** Prove regularity for the actual field equations and allowed metrics.

Written assessment; full claim formalization pending.

## bh_Schwarzschild_horizon_phase

**Source:** PDF 189:30-32; editor LF 9278:1.

**Assertion:** The r=2GM horizon becomes a surface of nontrivial fiber twist.

**Premises:** An invariant causal-horizon definition and a matching bundle configuration.

**Assessment — horizon_identification_missing:** No causal or optical calculation identifies the proposed phase surface with the GR horizon.

**Repair price:** Derive null propagation and the horizon location.

Written assessment; full claim formalization pending.

## bh_Schwarzschild_core

**Source:** PDF 189:32-35; editor LF 9280:1.

**Assertion:** The singular core is replaced by a compact smooth S3 torsional cycle.

**Premises:** A constructed core metric and matching conditions.

**Assessment — replacement_not_constructed:** A proposed topology alone does not supply a smooth extension of the exterior solution.

**Repair price:** Construct the core and prove smooth matching and finite invariants.

Written assessment; full claim formalization pending.

## bh_CS_curvature_bound

**Source:** PDF 189:34-35; editor LF 9282:1.

**Assertion:** Chern–Simons quantization bounds black-hole curvature invariants.

**Premises:** A coercive relation between the invariant and local curvature.

**Assessment — integral_to_pointwise_gap:** A fixed topological invariant need not uniformly bound curvature across metrics.

**Repair price:** Establish an analytic estimate or restrict to a controlled solution family.

Written assessment; full claim formalization pending.

## bh_Kerr_knot_replacement

**Source:** PDF 189:36-39; editor LF 9284:1.

**Assertion:** The Kerr ring becomes a stable knotted fiber around an S3 subbundle.

**Premises:** A specified knot, action, stability criterion and regular metric.

**Assessment — stable_replacement_not_derived:** A Hopf label does not supply stability or a nonsingular rotating solution.

**Repair price:** Construct the configuration and analyse perturbations.

Written assessment; full claim formalization pending.

## bh_Kerr_observables

**Source:** PDF 189:39-40; editor LF 9287:1.

**Assertion:** Frame dragging and ergosphere effects survive the regular replacement.

**Premises:** A rotating effective metric and observable comparisons.

**Assessment — observable_matching_missing:** No metric calculation preserves these particular effects.

**Repair price:** Compute the causal structure and rotational observables.

Written assessment; full claim formalization pending.

## bh_compactness_flux_regularization

**Source:** PDF 190:3-6; editor LF 9294:1.

**Assertion:** Compact S9 turns all cohomological obstructions into harmless topological fluxes.

**Premises:** Defined fields, obstruction groups and regularity assumptions.

**Assessment — compactness_insufficient:** Smooth global sections and analytic regularity must be proved; compactness alone does not do so.

**Repair price:** State admissible singularities and prove their exclusion.

Written assessment; full claim formalization pending.

## bh_universal_curvature_limit

**Source:** PDF 190:7-10; editor LF 9298:1.

**Assertion:** Every TUFT black-hole solution has finite limiting Kretschmann invariant.

**Premises:** A defined set of solutions and uniform local metric control.

**Assessment — universal_bound_unproved:** No solution class or estimate is supplied. Bounded curvature for a fixed smooth nondegenerate metric on a compact domain is only a conditional statement.

**Repair price:** Construct solutions and prove their individual and any uniform bounds.

Written assessment; full claim formalization pending.

## bh_table13_cores

**Source:** PDF 190:11-18; editor LF 9302:1.

**Assertion:** Table 13 contrasts GR singular cores with smooth TUFT S3/knot cores.

**Premises:** The unconstructed replacements and the GR reference metrics.

**Assessment — comparison_inherits_missing_geometry:** The table supplies no new curvature calculation.

**Repair price:** Link each proposed core to a checked solution.

Written assessment; full claim formalization pending.

## bh_bundle_geodesic_completeness

**Source:** PDF 190:19-23; editor LF 9310:1.

**Assertion:** A globally complete bundle makes physical worldlines phase-consistent and geodesically complete.

**Premises:** A physical affine connection, parameter and complete projected curves.

**Assessment — bundle_to_geodesic_gap:** Topological completeness and phase consistency are not geodesic completeness.

**Repair price:** Define and prove extension of the physical geodesic flow.

Written assessment; full claim formalization pending.

## bh_table13_horizons

**Source:** PDF 190:24-29; editor LF 9315:1.

**Assertion:** TUFT retains event horizons but regularizes their interiors.

**Premises:** A global causal structure and interior extension.

**Assessment — causal_horizon_unproved:** An event horizon is not established merely by naming a torsional phase surface.

**Repair price:** Construct the spacetime and identify the causal boundary.

Written assessment; full claim formalization pending.

## bh_infallers_extend

**Source:** PDF 190:30-34; editor LF 9321:1.

**Assertion:** Infallers cross a compact torsional region with extendable geodesics.

**Premises:** Metric regularity, an affine parameter and solved infaller trajectories.

**Assessment — extension_not_established:** Compactness alone does not provide the required geodesic extension.

**Repair price:** Solve the trajectories and prove extendability.

Written assessment; full claim formalization pending.

## bh_singularity_resolution_summary

**Source:** PDF 190:35-42; editor LF 9326:1.

**Assertion:** Smooth torsional cycles eliminate the singularity problem while retaining black holes.

**Premises:** All metric, solution, bound and completeness bridges.

**Assessment — summary_exceeds_construction:** Neither the table caption nor its summary establishes those missing bridges.

**Repair price:** Provide a regular black-hole family and quantitative comparison.

Written assessment; full claim formalization pending.

## bh_information_paradox_diagnosis

**Source:** PDF 190:43-49; editor LF 9334:1.

**Assertion:** The information paradox follows from an infinite horizon Hilbert space and unbounded entropy.

**Premises:** A state, evaporation map and subsystem assignment.

**Assessment — dimension_is_not_dynamics:** An infinite-dimensional system can evolve unitarily; finite dimension does not ensure unitarity.

**Repair price:** Specify the evolution and identify the information-loss step.

Written assessment; full claim formalization pending.

## bh_exact_information_resolution

**Source:** PDF 190:48-49; editor LF 9339:1.

**Assertion:** TUFT resolves the information paradox exactly without outside constructions.

**Premises:** A complete state-level unitary evaporation calculation.

**Assessment — exact_resolution_not_established:** The following dimension formula and proposed curve are not yet such a calculation.

**Repair price:** Construct the constrained Hilbert assignments and evolution.

Written assessment; full claim formalization pending.

## bh_compact_spectrum_finite

**Source:** PDF 190:50-52; editor LF 9341:1.

**Assertion:** Compact Hopf shells and Corollary 11 enforce finite Hilbert dimension.

**Premises:** A specified constrained topological state sector, not just a compact operator domain.

**Assessment — compactness_does_not_truncate_spectrum:** A compact elliptic problem generally has infinitely many discrete modes; finite topological sectors need an additional construction.

**Repair price:** Define the physical quotient or finite sector and prove its dimension.

Written assessment; full claim formalization pending.

## bh_horizon_dimension

**Source:** PDF 191:3-4; editor LF 9349:1.

**Assertion:** Theorem 34 yields dim H(S3,SU2,k)=k+1.

**Premises:** A precise TQFT assignment of states to boundaries versus amplitudes to closed manifolds.

**Assessment — TQFT_assignment_mismatch:** In the cited framework k+1 counts torus labels; a closed S3 gives an amplitude. The manuscript's S3 Hilbert assignment needs a separate definition.

**Repair price:** Specify the relevant surface, punctures, constraints and state functor.

Written assessment; full claim formalization pending.

## bh_area_level

**Source:** PDF 191:5-6; editor LF 9351:1.

**Assertion:** The horizon area obeys A=4G(k+gamma).

**Premises:** A positive-area regime, units and a derived topological shift.

**Assessment — area_relation_supplied:** Substitution gives A/(4G)=k+gamma for nonzero G, but no area operator or calibration is derived.

**Repair price:** Construct the area observable and determine gamma and units.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.area_level_relation`.

## bh_noncompact_level

**Source:** PDF 191:7-9; editor LF 9353:1.

**Assertion:** Noncompactness removes level quantization and makes the state count infinite.

**Premises:** Boundary conditions and allowed large gauge transformations.

**Assessment — noncompactness_claim_overbroad:** Level restrictions depend on gauge and boundary data, not compactness alone.

**Repair price:** State the action, boundary conditions and quantization argument.

Written assessment; full claim formalization pending.

## bh_finite_count_resolves

**Source:** PDF 191:8-9; editor LF 9354:1.

**Assertion:** Finite state count structurally resolves the paradox.

**Premises:** A unitary or isometric map on all admitted inputs.

**Assessment — finiteness_not_unitarity:** Finite erasure maps exist; state count alone imposes no reversibility.

**Repair price:** Prove preservation of all relevant input inner products.

Written assessment; full claim formalization pending.

## bh_partition_equals_dimension

**Source:** PDF 191:10-12; editor LF 9356:1.

**Assertion:** A closed horizon partition function equals Hilbert dimension as a TQFT theorem.

**Premises:** A product trace geometry X times S1 with specified state assignment.

**Assessment — trace_formula_overgeneralized:** The cited trace identity is geometry dependent; it is not an identity for every closed horizon manifold.

**Repair price:** Specify the trace construction and distinguish closed amplitudes from state counts.

Written assessment; full claim formalization pending.

## bh_area_entropy

**Source:** PDF 191:13-14; editor LF 9359:1.

**Assertion:** The zeta function gives S=A/(4G)-one-half log(A/(4G))+O(1).

**Premises:** A normalized physical density operator, entropy definition and the state count k+1.

**Assessment — entropy_count_area_conflict:** Any normalized distribution on k+1 states has entropy at most log(k+1); the displayed leading term grows linearly in k.

**Repair price:** Change or justify the state count, area relation or entropy identification.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.entropy_term_upper`, `GaugeBlackHoleRegularityObstructions.finite_entropy_bound`, `GaugeBlackHoleRegularityObstructions.existing_entropy_bound`.

## bh_entropy_asymptotic_gap

**Source:** PDF 191:13-14; editor LF 9359:1.

**Assertion:** The claimed large-area entropy is compatible with the finite count.

**Premises:** The supplied area-level relation, fixed shift and bounded O(1) remainder.

**Assessment — leading_growth_incompatible:** Lean checks log(d)/(d+gamma-1) tends to zero while (x-0.5 log x)/x tends to one. The bounded-remainder comparison is stated in the written review.

**Repair price:** Provide additional microstates or a different physical relation; a bounded remainder cannot supply linear growth.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.logarithmic_count_sublinear`, `GaugeBlackHoleRegularityObstructions.claimed_area_leading_ratio`.

## bh_Sen_log_universality

**Source:** PDF 191:15-17; editor LF 9361:1.

**Assertion:** The coefficient minus one half universally matches Sen's heat-kernel result.

**Premises:** The same ensemble, spacetime dimension and field content as the cited calculation.

**Assessment — citation_does_not_establish_universality:** The checked Sen example has ensemble- and field-dependent coefficients, so one universal coefficient is not supported.

**Repair price:** Recalculate the coefficient for the manuscript's exact field content and ensemble.

Written assessment; full claim formalization pending.

## bh_evaporation_level_law

**Source:** PDF 191:18-19; editor LF 9364:1.

**Assertion:** Evaporation follows k(t)=K-floor(alpha t).

**Premises:** A rate, nonnegative-level time domain and transitions between levels.

**Assessment — evaporation_law_supplied:** The rule needs a stopping condition and physical dynamics connecting different levels.

**Repair price:** Derive the rate and construct level-changing maps.

Written assessment; full claim formalization pending.

## bh_fusion_decomposition

**Source:** PDF 191:20-25; editor LF 9366:1.

**Assertion:** The total states decompose as a direct sum of black-hole/radiation tensor sectors.

**Premises:** Specified sectors, multiplicities, dimensions and constraints.

**Assessment — sector_accounting_missing:** Naming a fusion decomposition does not determine the allowed state or its sector weights.

**Repair price:** Give explicit spaces, constraints and normalized amplitudes.

Written assessment; full claim formalization pending.

## bh_fusion_coefficients

**Source:** PDF 191:25-26; editor LF 9371:1.

**Assertion:** The modular S-matrix computes exact Verlinde fusion coefficients.

**Premises:** A defined modular theory at each level.

**Assessment — conditional_TQFT_import:** Fusion coefficients concern representation multiplication, not yet evaporation amplitudes.

**Repair price:** Specify the TQFT data and the separate dynamical use.

Written assessment; full claim formalization pending.

## bh_exact_Page_entropy

**Source:** PDF 191:26-31; editor LF 9372:1.

**Assertion:** The radiation entropy exactly equals log min(K-m+1,m+1).

**Premises:** A normalized joint state with maximally entangled allowed factors.

**Assessment — dimension_bound_not_exact_entropy:** Dimensions bound possible entropy but do not fix the actual reduced state.

**Repair price:** Construct the state and prove the required entanglement rather than infer it from counts.

Written assessment; full claim formalization pending.

## bh_product_state_witness

**Source:** PDF 191:26-31; editor LF 9372:1.

**Assertion:** The proposed entropy follows from the two factor dimensions.

**Premises:** The ordinary two-factor interpretation without additional fusion constraints.

**Assessment — dimensions_alone_refuted:** An exact normalized idempotent product projector has a pure marginal and zero existing-library entropy, whereas the proposed K=2,m=1 value is log 2.

**Repair price:** Specify constraints excluding the witness and derive the actual state.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.productProjector_marginal`, `GaugeBlackHoleRegularityObstructions.productProjector_normalized`, `GaugeBlackHoleRegularityObstructions.productProjector_idempotent`, `GaugeBlackHoleRegularityObstructions.product_spectrum_entropy_zero`, `GaugeBlackHoleRegularityObstructions.product_state_not_proposed_Page`.

## bh_tensor_dimension_accounting

**Source:** PDF 191:20-31; editor LF 9366:1.

**Assertion:** A total K+1-dimensional system realizes both displayed unconstrained factors at intermediate steps.

**Premises:** The literal tensor-product interpretation and 0<m<K.

**Assessment — unconstrained_dimensions_incompatible:** (K-m+1)(m+1)>K+1 in the interior; constrained sectors could change this, but must be provided.

**Repair price:** Supply the constrained embedding and complete direct-sum dimension accounting.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.tensor_count_exceeds_initial`.

## bh_Page_reflection

**Source:** PDF 191:32-33; editor LF 9378:1.

**Assertion:** The proposed curve rises and falls symmetrically about K/2.

**Premises:** Integer 0<=m<=K for the supplied formula.

**Assessment — conditional_curve_symmetry_checked:** The reflection identity holds; it does not derive an entropy trajectory or emission time.

**Repair price:** Retain the identity with its domain and separate physical interpretation.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.proposedPage_reflection`.

## bh_Page_odd_peak

**Source:** PDF 191:32-33; editor LF 9378:1.

**Assertion:** The discrete curve peaks at m=K/2.

**Premises:** Integer emission steps and odd or even K.

**Assessment — odd_level_requires_two_central_steps:** For odd K, K/2 is not an integer; the two adjacent central values coincide. The checked equality is not a separate general maximum theorem.

**Repair price:** State parity and distinguish emission step from physical Page time.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.proposedPage_odd_two_peaks`.

## bh_Page_endpoints

**Source:** PDF 191:34-38; editor LF 9380:1.

**Assertion:** The supplied entropy formula is zero at complete evaporation.

**Premises:** Natural K and m=0 or K in the proposed arithmetic curve.

**Assessment — conditional_endpoints_checked:** Both endpoints evaluate to log 1=0; this does not establish the actual radiation density operator.

**Repair price:** Keep endpoint arithmetic distinct from a state-level proof.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.proposedPage_endpoints`.

## bh_level_zero_count

**Source:** PDF 191:39-41; editor LF 9385:1.

**Assertion:** SU2 level zero has only the trivial integrable label, so V(0)=1.

**Premises:** The ordinary integrable-label convention and its physical use.

**Assessment — label_count_conditional:** A one-label sector does not determine the dimension of all final radiation states.

**Repair price:** Specify which state sector the count represents.

Written assessment; full claim formalization pending.

## bh_endpoint_purity_unitarity

**Source:** PDF 191:39-41; editor LF 9385:1.

**Assertion:** A pure final state and V(0)=1 show unitary evaporation.

**Premises:** An injective norm-preserving evolution on arbitrary admitted inputs.

**Assessment — purity_does_not_imply_unitarity:** Exact Kraus-complete integer identities map two distinct pure projectors to the same pure projector. The complex-channel interpretation is an explicit import.

**Repair price:** Prove an isometry or unitary evolution for all inputs.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.erasure_Kraus_completeness`, `GaugeBlackHoleRegularityObstructions.erase_two_distinct_pure_inputs`, `GaugeBlackHoleRegularityObstructions.erase_not_injective`.

## bh_topological_class_types

**Source:** PDF 191:42-49; editor LF 9388:1.

**Assertion:** The count is protected by k in H3(S3;Z) and nonzero c1.

**Premises:** Specified level, Hopf and Chern classes on their correct domains.

**Assessment — class_identifications_missing:** A degree-three class, a Hopf homotopy class and a degree-two Chern class are different data; c1 cannot be a nonzero degree-two class on S3 itself.

**Repair price:** Name each base and map relating the classes.

Written assessment; full claim formalization pending.

## bh_fusion_associativity_unitarity

**Source:** PDF 191:50-51; editor LF 9396:1.

**Assertion:** Associativity of fusion coefficients enforces purity at every evaporation step.

**Premises:** Inner products, unitary associators and a dynamical state map.

**Assessment — associativity_not_dynamical_unitarity:** An associative coefficient algebra does not supply norm-preserving evolution.

**Repair price:** Construct the state maps and prove the relevant identities.

Written assessment; full claim formalization pending.

## bh_Hopf_spectral_protection

**Source:** PDF 191:52-53; editor LF 9398:1.

**Assertion:** The Hopf invariant protects V(k) from spectral instability throughout evaporation by Kato–Rellich.

**Premises:** A fixed operator family with analytic perturbation hypotheses and controlled topology.

**Assessment — perturbation_theorem_overextended:** Operator perturbation theory does not automatically control changing level or an evaporation channel.

**Repair price:** Specify operator domains, perturbation bounds and topology-preserving transitions.

Written assessment; full claim formalization pending.

## bh_topological_mode_cap

**Source:** PDF 192:3-5; editor LF 9405:1.

**Assertion:** A nonzero Chern class caps horizon modes and cures ordinary QFT.

**Premises:** A physical state truncation compatible with dynamics.

**Assessment — mode_cap_not_derived:** Discrete topology alone does not truncate an otherwise infinite compact spectral problem.

**Repair price:** Construct and justify the physical finite sector.

Written assessment; full claim formalization pending.

## bh_modular_radiation_transfer

**Source:** PDF 192:6-8; editor LF 9408:1.

**Assertion:** The modular S-matrix transfers all information into outgoing radiation.

**Premises:** A domain/codomain state map for the entire evaporation process.

**Assessment — modular_map_not_channel:** A label transformation has not been identified with the radiation evolution.

**Repair price:** Give the complete channel, states and conservation rules.

Written assessment; full claim formalization pending.

## bh_nonthermal_topological_state

**Source:** PDF 192:8-9; editor LF 9410:1.

**Assertion:** The final radiation is topologically ordered rather than a thermal bath.

**Premises:** A density operator, subsystem observables and a criterion of topological order.

**Assessment — state_claim_uncomputed:** Global purity is compatible with approximately thermal reduced observables; order is not calculated.

**Repair price:** Compute reduced states and define the claimed phase criterion.

Written assessment; full claim formalization pending.

## bh_companion_derivation

**Source:** PDF 192:10-12; editor LF 9412:1.

**Assertion:** Reference 234 supplies a full derivation, Sen validation and four falsifiable predictions.

**Premises:** Access to and audit of the companion manuscript.

**Assessment — companion_unreviewed:** A title listing was found but access attempts failed; its content has not been assessed.

**Repair price:** Obtain the full companion and audit its derivations independently.

Written assessment; full claim formalization pending.

## bh_global_regularization_program

**Source:** PDF 192:13-20; editor LF 9415:1.

**Assertion:** Universal Hopf geometry makes all sectors regular, UV finite and anomaly free.

**Premises:** Controlled finite-shell reductions, operator analysis and anomaly calculation.

**Assessment — programmatic_assertion:** Smooth topology, a discrete spectrum and indecomposability do not individually imply these physical conclusions.

**Repair price:** Prove each analytic and anomaly statement with explicit hypotheses.

Written assessment; full claim formalization pending.

## bh_all_sector_UV

**Source:** PDF 192:21-24; editor LF 9423:1.

**Assertion:** Theorem 74 says every odd-shell sector partition function is finite and scale independent.

**Premises:** A defined operator, measure, interaction and zero-mode treatment in each sector.

**Assessment — universal_conclusion_not_proved:** The proof offers a restricted determinant argument and does not cover all those data.

**Repair price:** Narrow the theorem or prove each sector's full functional integral.

Written assessment; full claim formalization pending.

## bh_shell_hierarchy_scope

**Source:** PDF 192:22-24; editor LF 9424:1.

**Assertion:** The UV assertion covers n=1 through 5 and the universal hierarchy.

**Premises:** Specified physical versus auxiliary roles and a controlled infinite limit.

**Assessment — hierarchy_extension_requires_scope:** n=5 includes S11 beyond earlier S9 selections; finite-shell statements alone give no uniform infinite-hierarchy bound.

**Repair price:** State shell roles and prove any limit or uniform estimates.

Written assessment; full claim formalization pending.

## bh_odd_heat_coefficient

**Source:** PDF 192:25-27; editor LF 9427:1.

**Assertion:** The critical odd-dimensional heat coefficient vanishes and zeta_P(0)=-dim ker P.

**Premises:** A smooth closed Riemannian Laplace-type setting with the appropriate spectral conventions.

**Assessment — conditional_heat_kernel_import:** The cited vanishing result requires operator and boundary hypotheses, not compactness alone.

**Repair price:** Specify the actual operators, ellipticity, domains, gauge fixing and determinant phase.

Written assessment; full claim formalization pending.

## bh_zeta_scale_derivative

**Source:** PDF 192:25-27; editor LF 9427:1.

**Assertion:** The nonzero-mode zeta determinant is scale independent even when zeta_P(0)=-b.

**Premises:** Differentiability at zero and zeta_(P/mu²)(s)=exp(2 log(mu)s)zeta_P(s).

**Assessment — missing_scale_term:** The actual derivative yields a determinant shift +2b log(mu).

**Repair price:** Retain the scale term or prove a cancelling normalization.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.scaledZeta_derivative`, `GaugeBlackHoleRegularityObstructions.logdet_scale_shift`.

## bh_nonzero_kernel_scale

**Source:** PDF 192:25-27; editor LF 9427:1.

**Assertion:** The scale-independence conclusion covers nonzero kernel dimension.

**Premises:** The supplied value zeta_P(0)=-b with b nonzero.

**Assessment — conditional_counterexample_to_inference:** At mu=2, the checked shift is nonzero. No specific geometric operator is constructed by this check.

**Repair price:** Treat zero modes and normalization explicitly.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.nonzero_kernel_scale_dependence`.

## bh_zero_kernel_special_case

**Source:** PDF 192:25-27; editor LF 9427:1.

**Assertion:** A restricted determinant can be scale independent in the zero-kernel case.

**Premises:** The same analytic scaling formula with b=0.

**Assessment — conditional_repair_available:** The scale term vanishes when the supplied kernel dimension is zero.

**Repair price:** State and prove the zero-kernel and operator hypotheses.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.zero_kernel_scale_independence`.

## bh_primed_determinant_zero_modes

**Source:** PDF 192:27-29; editor LF 9429:1.

**Assertion:** A primed determinant suffices to make each Gaussian partition integral finite.

**Premises:** A specified measure or quotient for omitted zero modes.

**Assessment — omitted_coordinates_uncontrolled:** An unconstrained real zero mode has integrand one and infinite Lebesgue mass. A compact domain or gauge quotient would be an additional input.

**Repair price:** Define and evaluate the zero-mode measure or quotient.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.unconstrained_zero_mode_integral_diverges`.

## bh_all_actions_Gaussian

**Source:** PDF 192:27-29; editor LF 9429:1.

**Assertion:** Every sector action is exactly quadratic and Gaussian.

**Premises:** The action written in the integrated fields, including nonabelian interactions.

**Assessment — Gaussian_assertion_not_established:** Quadratic curvature expressions need not be quadratic in connection variables; spectral decomposition does not remove interactions.

**Repair price:** Expand the full action and distinguish exact Gaussian sectors from approximations.

Written assessment; full claim formalization pending.

## bh_no_loops_counterterms

**Source:** PDF 192:28-29; editor LF 9430:1.

**Assertion:** Exact determinants remove all higher loops and counterterms.

**Premises:** Exact Gaussianity, measure control and uniform perturbative estimates.

**Assessment — determinant_does_not_certify_full_theory:** A regularized determinant does not prove convergence or cancellation of every interacting contribution.

**Repair price:** Prove the interaction and renormalization claims independently.

Written assessment; full claim formalization pending.

## bh_dark_sector_no_inputs

**Source:** PDF 192:30-35; editor LF 9432:1.

**Assertion:** Holonomy and torsion derive the dark sector from action 22 without extra fields or parameters.

**Premises:** A completed reduction, calibrated couplings and initial/boundary data.

**Assessment — deductive_chain_not_completed:** The listed chain does not supply its physical maps or evaluate its coefficients.

**Repair price:** Account for every reduction, coupling and dynamical input.

Written assessment; full claim formalization pending.

## bh_charge_forces_Chern

**Source:** PDF 192:36-38; editor LF 9438:1.

**Assertion:** Theorem 6 proves charge quantization forces nonzero c1.

**Premises:** Theorem 6 with well-defined premises and the relevant Chern class.

**Assessment — earlier_obstruction_unresolved:** The earlier audit found a definition problem; citing that statement does not repair the implication.

**Repair price:** Repair the charge construction and separately prove the nonzero class.

Written assessment; full claim formalization pending.

## bh_Chern_forces_holonomy

**Source:** PDF 192:38-41; editor LF 9440:1.

**Assertion:** Theorem 15 makes nonzero c1 imply nonzero fiber connection holonomy.

**Premises:** A defined loop, connection normalization and exponentiated phase.

**Assessment — holonomy_domain_gap:** A Chern period is not automatically the same as a real connection integral or nontrivial group holonomy.

**Repair price:** Specify the loop and gauge-invariant observable and prove the implication.

Written assessment; full claim formalization pending.

## bh_holonomy_to_vacuum

**Source:** PDF 192:41-44; editor LF 9443:1.

**Assertion:** Fiber averaging gives a constant Lambda_hol g term and exactly w=-1.

**Premises:** A dimensional reduction and physical vacuum stress tensor.

**Assessment — stress_reduction_missing:** The conditional ratio is distinct from the missing averaging and normalization step; Theorem 75 is cited explicitly.

**Repair price:** Derive the stress tensor and its coefficient before applying the ratio.

Written assessment; full claim formalization pending.

## bh_twist_to_torsion

**Source:** PDF 193:3-4; editor LF 9452:1.

**Assertion:** Theorem 15 turns nontrivial fiber twist into spacetime torsion.

**Premises:** A chosen affine connection and a physical projection.

**Assessment — torsion_identification_missing:** Curvature of a principal connection is not automatically torsion of a spacetime connection.

**Repair price:** Define the connection and compute its torsion.

Written assessment; full claim formalization pending.

## bh_Newtonian_source_reference

**Source:** PDF 193:4-5; editor LF 9453:1.

**Assertion:** Theorem 77 supplies torsion-modified Poisson equation 214.

**Premises:** The referenced theorem's Newtonian reduction assumptions.

**Assessment — reduction_unproved_source_obstruction:** Theorem 77 is now read. Its Newtonian reduction is asserted without the tensor expansion, and the smooth constant-coefficient curl source vanishes.

**Repair price:** Derive the reduction, spatial operators and coefficient units.

Written assessment; full claim formalization pending.

**Continuation:** regularization_anomaly_pending_review.md; ra_Newtonian_projection.

## bh_flux_to_radial_profile

**Source:** PDF 193:5-8; editor LF 9454:1.

**Assertion:** Integral flux quantization forces |Omega(r)|=n/r.

**Premises:** A field equation, symmetry, metric, boundary data and relation between F and Omega.

**Assessment — integral_does_not_fix_profile:** A quantized surface integral alone does not determine a pointwise radial law.

**Repair price:** Derive the local profile from the full equations.

Written assessment; full claim formalization pending.

## bh_density_to_flat_velocity

**Source:** PDF 193:8-10; editor LF 9457:1.

**Assertion:** Theorem 78 derives constant asymptotic circular velocity from a 1/r² density.

**Premises:** The referenced theorem's density, geometry and dynamical assumptions.

**Assessment — conditional_potential_invalid_source_route:** Theorem 78 is now read. The logarithmic potential gives constant speed conditionally, but the printed curl source, cylindrical Laplacian and source normalization do not derive that potential.

**Repair price:** Choose one geometry and derive a correctly normalized source and boundary-value solution.

Written assessment; full claim formalization pending.

**Continuation:** regularization_anomaly_pending_review.md; ra_every_galaxy_flat.

## bh_no_halo_parameters

**Source:** PDF 193:10-10; editor LF 9459:1.

**Assertion:** The dark-matter construction introduces no particles, halo profiles or density parameters.

**Premises:** A complete accounting of couplings, modes and boundary data.

**Assessment — parameter_count_not_established:** Absence of named fit parameters is not a derivation of all amplitudes and profiles.

**Repair price:** List and evaluate every independent physical input.

Written assessment; full claim formalization pending.

## bh_mass_spectrum_claim

**Source:** PDF 193:11-14; editor LF 9460:1.

**Assertion:** All particle masses follow from compact spectra with only the Fermi-constant unit conversion.

**Premises:** The earlier determinant, mass, eigenvalue and normalization constructions.

**Assessment — earlier_mass_gaps_remain:** Computability of mathematical data does not resolve the previously recorded extraction and physical-identification gaps.

**Repair price:** Complete the earlier mass and normalization derivations.

Written assessment; full claim formalization pending.

## bh_structural_predictions

**Source:** PDF 193:14-18; editor LF 9463:1.

**Assertion:** The zero-parameter mechanism predicts w=-1, flat and quantized velocities, Tully–Fisher and no DM particle.

**Premises:** Separate quantitative derivations and falsification criteria for each output.

**Assessment — prediction_list_not_derivation:** These are distinct assertions with distinct missing physical bridges.

**Repair price:** Provide an individual derivation and observable protocol for each.

Written assessment; full claim formalization pending.

## bh_Tully_Fisher_prediction

**Source:** PDF 193:16-18; editor LF 9465:1.

**Assertion:** The same mechanism yields Tully–Fisher scaling.

**Premises:** A relation between baryonic mass, geometry and circular velocity.

**Assessment — scaling_not_derived_here:** A flat rotation curve alone does not determine the mass-velocity scaling or normalization.

**Repair price:** Derive both the exponent and coefficient with their domains.

Written assessment; full claim formalization pending.

## bh_every_mode_flat

**Source:** PDF 193:19-22; editor LF 9468:1.

**Assertion:** Every admissible torsion eigenmode gives a constant galactic rotation velocity by Theorem 78.

**Premises:** A precise admissible mode class and the referenced theorem's hypotheses.

**Assessment — universal_mode_claim_not_derived:** Theorem 78 specifies a cylindrical configuration without establishing the asserted result for every admissible mode or galaxy.

**Repair price:** Define the admissible modes and retain or prove all symmetry and boundary restrictions.

Written assessment; full claim formalization pending.

**Continuation:** regularization_anomaly_pending_review.md; ra_every_galaxy_flat.

## bh_discrete_velocities

**Source:** PDF 193:23-27; editor LF 9472:1.

**Assertion:** A discrete twisted-Laplacian spectrum yields discrete clusters of galaxy velocities.

**Premises:** An observable map with fixed mode amplitudes and independently selected eigenmodes.

**Assessment — discrete_spectrum_not_discrete_observable:** Continuous superpositions and real coefficients can give continuous observables even with discrete eigenvalues.

**Repair price:** Derive amplitudes, selection and the velocity map before predicting clusters.

Written assessment; full claim formalization pending.

## bh_w_all_redshifts

**Source:** PDF 193:28-31; editor LF 9477:1.

**Assertion:** Topology makes w=-1 at every redshift and a measured departure falsifies the prediction.

**Premises:** A nonzero physical vacuum component and a model for inferred effective w.

**Assessment — conditional_prediction_needs_bridge:** The ratio follows from vacuum stress, not from topology alone; observational mixture and inference must be specified.

**Repair price:** Derive the stress and define the observable falsifier.

Written assessment; full claim formalization pending.

## bh_no_DM_particle_exists

**Source:** PDF 193:32-36; editor LF 9481:1.

**Assertion:** No DM particle exists and direct or indirect searches must be null.

**Premises:** An exhaustive physical spectrum and interaction analysis.

**Assessment — nonrequirement_not_nonexistence:** Replacing selected gravitational effects does not exclude an additional particle species.

**Repair price:** Prove exhaustiveness and calculate allowed detection channels.

Written assessment; full claim formalization pending.

## bh_mode_coherent_lensing_growth

**Source:** PDF 193:37-41; editor LF 9486:1.

**Assertion:** The same eigenvalues produce correlated lens delays and purely kinematic growth changes.

**Premises:** Propagation and perturbation equations with couplings and state correlations.

**Assessment — shared_label_not_correlation:** A common spectrum does not determine a cross-correlation or a growth response.

**Repair price:** Solve both observables and calculate their correlation.

Written assessment; full claim formalization pending.

## bh_Chern_cycles

**Source:** PDF 193:42-46; editor LF 9491:1.

**Assertion:** Nonzero c1 makes noncontractible cycles produce nontrivial parallel-transport phase.

**Premises:** A distinction between loops, two-cycles and the base topology.

**Assessment — cycle_degree_conflation:** CP4 is simply connected although it has nontrivial two-cycles; curved connections can have holonomy around contractible loops.

**Repair price:** State the correct cycles and compute the holonomy.

Written assessment; full claim formalization pending.

## bh_Chern_period

**Source:** PDF 193:46-51; editor LF 9495:1.

**Assertion:** Equation 206 evaluates (1/2pi) integral_CP1 F=c1=1.

**Premises:** Normalized curvature and a chosen generator, orientation and sign convention.

**Assessment — conditional_topological_period:** A Chern period does not by itself provide a spacetime energy density or metric stress.

**Repair price:** State the normalization and derive the physical conversion separately.

Written assessment; full claim formalization pending.

## bh_fiber_average_stress

**Source:** PDF 194:3-7; editor LF 9506:1.

**Assertion:** Averaging a curvature two-form over S1 yields a four-dimensional Lambda_hol g term.

**Premises:** A type-correct fiber integral or contraction and a full effective-action reduction.

**Assessment — fiber_average_type_and_action_gap:** Horizontal curvature restricts trivially as a two-form on a one-dimensional fiber; its conversion to a stress tensor requires additional operations.

**Repair price:** Specify the reduction map, tensor operations and variational calculation.

Written assessment; full claim formalization pending.

## bh_topological_Lambda_constant

**Source:** PDF 194:7-9; editor LF 9510:1.

**Assertion:** The fixed Chern period makes Lambda_hol a geometric constant.

**Premises:** A coefficient independent of dynamical fields, metric scales and units.

**Assessment — integer_does_not_fix_coefficient:** A fixed integer does not fix all factors converting it to a dimensionful stress coefficient.

**Repair price:** Derive and audit the entire coefficient.

Written assessment; full claim formalization pending.

## bh_vacuum_theorem_premise

**Source:** PDF 194:10-12; editor LF 9513:1.

**Assertion:** Theorem 75 assumes the holonomy contribution supplied by Theorem 79.

**Premises:** The referenced averaging theorem and a specified effective stress definition.

**Assessment — conditional_result_unestablished_premise:** Theorem 79 is now read. Its CS domain, action/level identification, one-loop exactness, determinant product and physical vacuum map remain unproved; the local equation-of-state ratio remains conditional.

**Repair price:** Construct the vacuum term independently of the ratio calculation.

Written assessment; full claim formalization pending.

**Continuation:** regularization_anomaly_pending_review.md; ra_CS_vacuum_exponent.

## bh_vacuum_ratio

**Source:** PDF 194:13-17; editor LF 9516:1.

**Assertion:** For T_Lambda=-(Lambda/(8piG))g, rho=Lambda/(8piG) and p=-rho imply w=-1.

**Premises:** Nonzero physical rho and the stated metric/stress convention.

**Assessment — conditional_ratio_checked:** The scalar division is valid for nonzero rho; it does not derive Lambda or a physical stress tensor.

**Repair price:** Retain the hypothesis and prove the geometric-to-physical identification.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.vacuum_equation_of_state`.

## bh_zero_vacuum_density

**Source:** PDF 194:15-17; editor LF 9518:1.

**Assertion:** The ratio w=p/rho remains defined as -1 without a nonzero-density condition.

**Premises:** A meaningful nonzero-density equation-of-state ratio.

**Assessment — missing_nonzero_hypothesis:** At rho=0 the physical ratio is undefined; Lean's totalized field division yields zero rather than minus one.

**Repair price:** Exclude zero density when stating this equation of state.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeBlackHoleRegularityObstructions.zero_density_ratio_not_minus_one`.

## bh_Einstein_Lambda_sign

**Source:** PDF 194:6-17; editor LF 9509:1.

**Assertion:** The plus Lambda g on the equation's right matches the later negative metric stress term.

**Premises:** One consistent Einstein-equation normalization and side convention.

**Assessment — sign_convention_unreconciled:** The displayed forms use different signs without explaining the rearrangement or normalization.

**Repair price:** Write one convention and derive both displayed formulas from it.

Written assessment; full claim formalization pending.

## bh_topology_no_finetuning

**Source:** PDF 194:18-21; editor LF 9521:1.

**Assertion:** Topological integrality fixes exact w=-1 and forbids any dynamical alternative.

**Premises:** A derived pure vacuum stress and treatment of all other contributions.

**Assessment — topology_to_variation_gap:** A metric-independent topological action has zero metric variation, unlike a volume term with vacuum stress.

**Repair price:** Derive the effective volume term and state the full model's allowed components.

Written assessment; full claim formalization pending.

## bh_vacuum_energy_problem_absent

**Source:** PDF 194:22-28; editor LF 9525:1.

**Assertion:** There is no cosmological-constant problem because no field-mode vacuum sum is present.

**Premises:** A complete treatment of all quantum fields and their effective gravitational contributions.

**Assessment — vacuum_contributions_not_removed:** Assigning one topological term does not prove other fields' vacuum effects vanish or cancel.

**Repair price:** Calculate or exclude those contributions with a specified measure and symmetry.

Written assessment; full claim formalization pending.

## bh_Raychaudhuri_import

**Source:** PDF 194:29-31; editor LF 9532:1.

**Assertion:** Equation 208 gives the torsion-modified Raychaudhuri equation.

**Premises:** A timelike congruence, affine connection, conventions and complete torsion terms.

**Assessment — geometric_equation_supplied:** A single scalar symbol T does not define the full Riemann–Cartan dynamics.

**Repair price:** Derive the equation for the chosen connection and identify all terms.

Written assessment; full claim formalization pending.

## bh_Raychaudhuri_reduction

**Source:** PDF 194:32-34; editor LF 9535:1.

**Assertion:** Setting theta=3H yields dot H=-4piG(rho+p)+T/3.

**Premises:** An additional Friedmann-type constraint and the homogeneous reductions.

**Assessment — missing_constraint_repeated:** The displayed substitution alone gives another equation; the earlier checked obstruction and conditional repair apply.

**Repair price:** State and derive the missing constraint.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeDarkSectorObstructions.raychaudhuri_reduction_needs_constraint`, `GaugeDarkSectorObstructions.raychaudhuri_with_flat_constraint`.

## bh_constant_H_balance

**Source:** PDF 194:35-38; editor LF 9538:1.

**Assertion:** Constant H gives T=12piG(rho+p).

**Premises:** Equation 209 and dot H=0.

**Assessment — conditional_algebra_checked:** The balance is valid conditional algebra, while the underlying reduction remains open.

**Repair price:** Preserve the equation's hypotheses and solve the full system.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeDarkSectorObstructions.constant_H_balance`.

## bh_constant_H_no_acceleration

**Source:** PDF 194:35-39; editor LF 9538:1.

**Assertion:** Constant H means no true late-time acceleration.

**Premises:** Positive nonzero H and the standard definitions H=a'/a, q=-aa''/(a')².

**Assessment — constant_H_accelerates:** An exponential scale factor has positive second derivative and q=-1; constant H does not mean constant a'.

**Repair price:** Correct the kinematic interpretation and distinguish coasting expansion.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeDarkSectorObstructions.exponentialScale_deriv`, `GaugeDarkSectorObstructions.exponentialScale_second_deriv`, `GaugeDarkSectorObstructions.positive_constant_H_accelerates`, `GaugeDarkSectorObstructions.constant_H_deceleration`, `GaugeDarkSectorObstructions.coasting_rate_deriv`.

## bh_refractive_mode_ansatz

**Source:** PDF 195:3-12; editor LF 9548:1.

**Assertion:** Holonomy produces N=1+epsilon with epsilon=sum c_n lambda_n²/H0² f_n(z).

**Premises:** A convergent mode expansion, real coefficients, units and propagation kernels.

**Assessment — propagation_ansatz_supplied:** No kernels, amplitudes, dimensional conversion or convergence proof are provided.

**Repair price:** Derive the expansion and evaluate all inputs.

Written assessment; full claim formalization pending.

## bh_discrete_operator_modes

**Source:** PDF 195:11-12; editor LF 9556:1.

**Assertion:** The twisted Laplacian over CP4 has discrete eigenvalues entering propagation.

**Premises:** A specified elliptic operator, domain, geometry and mode normalization.

**Assessment — conditional_spectral_import:** A discrete spectrum needs the operator hypotheses and still leaves mode coefficients undetermined.

**Repair price:** Specify the operator and establish the physical coupling.

Written assessment; full claim formalization pending.

## bh_luminosity_endpoint_bias

**Source:** PDF 195:12-14; editor LF 9557:1.

**Assertion:** The observed distance equals the constant-H distance times 1-epsilon(z)+O(epsilon²).

**Premises:** The later path integral with small bias over the entire path.

**Assessment — endpoint_average_error_repeated:** The first-order correction is a path average; the existing linear-bias witness gives one half of the endpoint correction.

**Repair price:** Use the integrated bias and control the remainder uniformly.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeDarkSectorObstructions.reciprocal_bias_exact`, `GaugeDarkSectorObstructions.integrated_linear_bias`, `GaugeDarkSectorObstructions.average_linear_bias`, `GaugeDarkSectorObstructions.average_bias_not_endpoint`.

## bh_deceleration_bias_sign

**Source:** PDF 195:15-18; editor LF 9560:1.

**Assertion:** q_obs=q_true-d epsilon/d log(1+z)+O(epsilon²), with q_true=0.

**Premises:** D=d_L/(1+z), H_inf=1/D', the printed integral and standard q.

**Assessment — kinematic_baseline_and_sign_errors:** Those conventions yield q_true=-1 and a positive derivative term. Existing checks include a small-bias counterexample to the printed sign inference.

**Repair price:** Correct the baseline and derive q from one consistent inference convention.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeDarkSectorObstructions.inferredH_deriv`, `GaugeDarkSectorObstructions.inferred_deceleration_plus_sign`, `GaugeDarkSectorObstructions.small_bias_positive_slope_not_negative_q`.

## bh_balance_proof

**Source:** PDF 195:19-19; editor LF 9564:1.

**Assertion:** The balance follows by setting dot H=0 in equation 209.

**Premises:** The supplied reduced equation.

**Assessment — conditional_proof_step:** This step is valid but cannot repair the missing derivation of equation 209.

**Repair price:** Retain the conditional step and prove the prerequisite.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeDarkSectorObstructions.constant_H_balance`.

## bh_phase_to_medium

**Source:** PDF 195:20-25; editor LF 9565:1.

**Assertion:** The ratio of open-path holonomy phase to metric phase is indistinguishable from a refractive index.

**Premises:** Endpoint gauge conventions and a physical propagation/clock model.

**Assessment — phase_to_observables_missing:** An open-path phase needs gauge conventions and does not alone specify travel time, redshift or beam area.

**Repair price:** Derive those observables and show the claimed equivalence.

Written assessment; full claim formalization pending.

## bh_distance_integral

**Source:** PDF 195:26-26; editor LF 9571:1.

**Assertion:** The luminosity distance is (1+z) integral_0^z dz'/(H0 N(z')).

**Premises:** A derived redshift, distance-duality and null-propagation law.

**Assessment — distance_law_supplied:** The formula can be analysed conditionally but is not derived from phase alone.

**Repair price:** Establish the optical assumptions and then perform the path expansion.

Written assessment; full claim formalization pending.

## bh_flux_quantizes_propagation

**Source:** PDF 195:27-30; editor LF 9572:1.

**Assertion:** Quantized flux discretizes the eigenvalues and fixes the propagation bias.

**Premises:** A specified operator family and an observable map including all amplitudes.

**Assessment — flux_not_complete_spectral_derivation:** Integral quantization does not compute the full spectrum, kernels or continuous coefficients.

**Repair price:** Solve the operator problem and determine mode amplitudes.

Written assessment; full claim formalization pending.

## bh_deceleration_proof

**Source:** PDF 195:31-32; editor LF 9576:1.

**Assertion:** Applying q=-1-dot H/H² gives equation 213 with q_true=0.

**Premises:** The same nonzero constant-H and inference definitions.

**Assessment — proof_repeats_baseline_error:** The printed definition itself gives q=-1 for constant H.

**Repair price:** Recompute the derivation using a single set of definitions.

Kernel checks cover the named conditional identity, bound or witness only; the full physical assertion is not certified.

**Checked declarations:** `GaugeDarkSectorObstructions.constant_H_deceleration`, `GaugeDarkSectorObstructions.inferred_deceleration_plus_sign`.

## bh_redshift_drift_prediction

**Source:** PDF 195:33-35; editor LF 9578:1.

**Assertion:** Redshift drift tracks constant H0 and distinguishes this model from LCDM.

**Premises:** Observer/source clocks, redshift and propagation equations.

**Assessment — drift_observable_not_calculated:** A background H value alone does not calculate the observed drift under the proposed optical bias.

**Repair price:** Derive the actual drift as a function of redshift.

Written assessment; full claim formalization pending.

## bh_lens_delay_prediction

**Source:** PDF 195:35-36; editor LF 9580:1.

**Assertion:** Strong-lens time delays exhibit anomalies locked to the lambda_n spectrum.

**Premises:** A lens solution, mode amplitudes and propagation paths.

**Assessment — delay_signature_not_calculated:** Shared eigenvalue labels do not give time delays or their covariance.

**Repair price:** Calculate delays and their spectral selection.

Written assessment; full claim formalization pending.

## bh_siren_prediction

**Source:** PDF 195:36-37; editor LF 9581:1.

**Assertion:** Standard sirens directly test N(z) without supernova calibration.

**Premises:** Gravitational-wave emission and propagation relative to electromagnetic propagation.

**Assessment — siren_comparison_missing:** Calibration independence alone does not show both distance observables respond as asserted.

**Repair price:** Derive gravitational and electromagnetic signal distances in the model.

Written assessment; full claim formalization pending.

## bh_growth_index_prediction

**Source:** PDF 195:37-38; editor LF 9582:1.

**Assertion:** No extra fluid makes growth purely kinematic with gamma different from 0.55.

**Premises:** Perturbed gravitational equations, matter couplings and initial data.

**Assessment — growth_claim_not_derived:** Modified geometry can alter dynamical growth even without an added fluid; no index is calculated.

**Repair price:** Solve the linear perturbation equations and compute gamma.

Written assessment; full claim formalization pending.

## bh_projected_torsion_mechanism

**Source:** PDF 195:39-42; editor LF 9584:1.

**Assertion:** The fiber twist induces projected spacetime torsion without extra particle species.

**Premises:** A type-correct connection projection and effective action.

**Assessment — torsion_projection_pending:** The section reference names an earlier mechanism but does not supply the reduction here.

**Repair price:** Define and compute the projected connection and stress.

Written assessment; full claim formalization pending.

## bh_general_Newtonian_remark

**Source:** PDF 195:43-47; editor LF 9588:1.

**Assertion:** Remark 45 says every relevant Einstein–Cartan projection has a geometric Poisson source at nonzero flux.

**Premises:** Theorem 77, a controlled Newtonian limit and coupling/scale conditions.

**Assessment — generality_not_derived:** Theorem 77 and the end of Remark 45 have now been read. Neither derives the claimed general source or its validity at all scales.

**Repair price:** Provide the effective reduction and its approximation domain.

Written assessment; full claim formalization pending.

**Continuation:** regularization_anomaly_pending_review.md; ra_Newtonian_projection.

## bh_galaxy_configuration_scope

**Source:** PDF 195:48-50; editor LF 9593:1.

**Assertion:** Cylindrical symmetry is a galaxy configuration assumption, not a universal axiom.

**Premises:** Theorem 78 and a specified disk approximation.

**Assessment — scope_distinction_not_derivation:** Theorem 78 confirms that cylindrical symmetry is supplied, but its logarithmic integration uses the incompatible spherical source behavior and does not establish the universal claim.

**Repair price:** Track the chosen radial operator, source normalization and galaxy approximation.

Written assessment; full claim formalization pending.

**Continuation:** regularization_anomaly_pending_review.md; ra_every_galaxy_flat.

## bh_other_configuration_continuation

**Source:** PDF 195:50-51; editor LF 9595:1.

**Assertion:** Spherical halos, cosmological perturbations and lensing have other configurations.

**Premises:** The continuation of Remark 45 on page 196.

**Assessment — no_additional_parameter_claim_unproved:** The p.196 continuation asserts other profiles from the same mechanism with no extra parameters, without constructing those configurations or evaluating their coefficients and boundary data.

**Repair price:** Compute the separate profiles and list every input.

Written assessment; full claim formalization pending.

**Continuation:** regularization_anomaly_pending_review.md; ra_other_profiles.

