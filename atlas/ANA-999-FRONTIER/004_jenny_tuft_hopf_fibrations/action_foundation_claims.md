# Action and connection foundations: claim ledger

Initial mapping of PDF pages 56–65. The 283 assessments classify 424 substantive fragments; 26 layout fragments are separate. This is source coverage, not a certificate of complete scientific or formal review.

## af_fig9_c1

**Source:** 56:3-4.

The Hopf line bundle has first Chern class one and is nontrivial.

**Verdict:** valid_conditional. The standard finite complex Hopf bundle has the stated integral class; its universal circle-bundle construction is legitimate. Physical interpretation does not follow from that class alone.

**Premises/imports:** standard complex Hopf bundle; Chern-class convention.

**Repair and price:** Retain the topology and state separately the chosen connection, metric and physical map.

**Review:** action_section_pending_review.md, section 1.

## af_fig9_contact

**Source:** 56:5-6.

Nonzero first Chern class forces the contact condition for the connection.

**Verdict:** inference_not_established. Nonzero Chern class fixes a cohomology class, not pointwise contact for every connection. Adding a pulled-back base one-form changes curvature without changing the class and can destroy pointwise contact.

**Premises/imports:** specified principal connection; nondegenerate curvature at every base point.

**Repair and price:** Choose and justify the canonical connection or impose nondegeneracy. Do not promote its contact property to a consequence of c1 alone.

**Review:** action_section_pending_review.md, section 19.

## af_fig9_horizontal

**Source:** 56:7-9.

The horizontal distribution is the metric-orthogonal complement of the fiber and gives the Hopf connection.

**Verdict:** valid_with_explicit_choice. The round metric defines an invariant orthogonal connection whose horizontal distribution equals the standard contact kernel. This describes a chosen connection, not all possible connections.

**Premises/imports:** round invariant metric; orthogonal connection.

**Repair and price:** State the metric and orthogonality choice explicitly; avoid using the existence of that connection as its uniqueness proof.

**Review:** action_section_pending_review.md, section 2.

## af_fig9_connection

**Source:** 56:10-11.

A connection is the gauge potential in the principal-bundle dictionary.

**Verdict:** valid_with_type_distinctions. An equivariant complement defines a principal connection. Its principal connection form, horizontal tensorial forms and local base gauge potentials are distinct objects.

**Premises/imports:** principal bundle; equivariant horizontal complement.

**Repair and price:** Specify which object the phrase gauge potential denotes at each step; retain the principal form's vertical reproduction law.

**Review:** action_section_pending_review.md, section 2.

## af_fig9_coexact

**Source:** 56:12-14.

Coexact forms are precisely horizontal dual sections and gauge potentials.

**Verdict:** false_as_printed. Coclosed or coexact does not mean horizontal. On the standard round S3 the Hopf contact form is coexact yet evaluates nontrivially on the vertical Reeb field. Delta A = 0 alone is coclosedness.

**Premises/imports:** Hodge decomposition; chosen round geometry; distinction between analytic and pointwise conditions.

**Repair and price:** Impose horizontality separately and define an invariant operator domain. Do not identify the space of coexact forms with a pointwise contact subbundle.

**Review:** action_section_pending_review.md, section 3.

**Bounded formal evidence:** GaugeIntroductionChecks.normalized_vector_not_horizontal. Checks the abstract normalized vertical-evaluation obstruction. Coexactness of the S3 Hopf form and its differential-geometric interpretation remain written.

## af_fig9_reeb

**Source:** 56:15-18.

The fiber Reeb field satisfies star d R-flat = 2n R-flat on every odd sphere.

**Verdict:** degree_mismatch_beyond_s3. Star d sends a one-form on dimension 2n+1 to a (2n−1)-form, so the printed one-form eigenvalue equation has matching degrees only at n=1.

**Premises/imports:** Hodge star on the stated dimension; Reeb metric dual.

**Repair and price:** Restrict the identity to S3 or construct a different operator and domain, with its spectrum derived anew.

**Review:** action_section_pending_review.md, section 1.

## af_fig9_unique

**Source:** 56:19-21.

Schur's lemma uniquely selects star d on the horizontal gauge potentials on every shell.

**Verdict:** uniqueness_not_established. Schur's lemma on a representation does not by itself classify all differential operators, their lower-order terms or domains. Even-degree curl also needs a factor of i for the asserted self-adjoint convention.

**Premises/imports:** operator domain; equivariance representation; derivative order; lower-order terms; adjoint convention.

**Repair and price:** Prove a classification with these restrictions. Distinguish uniqueness of a principal symbol from uniqueness of an operator.

**Review:** action_section_pending_review.md, section 17.

## af_fig9_spectral

**Source:** 56:22-24.

The Beltrami equation is the spectral equation of the principal connection one-form.

**Verdict:** identification_not_established. A principal connection form reproduces vertical generators, whereas a horizontal tensorial field vanishes on them. The asserted eigenfield identification does not give the required bundle/domain maps.

**Premises/imports:** connection reproduction law; horizontal form domain; spectral operator.

**Repair and price:** Specify a map from the appropriate connection data into a linear spectral domain and prove that the resulting equation has the claimed interpretation.

**Review:** action_section_pending_review.md, section 3.

## af_fig9_frames

**Source:** 56:25-27.

The frame and potential bundles coincide and their parallel transport is Beltrami flow.

**Verdict:** bundle_identification_fails. The Hopf associated unitary line frames are over S2; tangent frames and covectors of S3 have different bases, fibers and ranks. Proposition 4's valid line transport does not identify these bundles.

**Premises/imports:** base and fiber data; representation and rank; unitary versus full linear frames.

**Repair and price:** Give explicit maps between the specified bundles. Preserve the valid line-bundle construction without calling it gravitational-frame unification.

**Review:** action_section_pending_review.md, section 5.

## af_fig9_mass

**Source:** 56:28-30.

Beltrami eigenvalues are particle masses by standard Kaluza–Klein reasoning.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_fig9_forcing

**Source:** 56:31-33.

All nine arrows from nonzero Chern class to masses are forced, with no connection or operator choice.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_flow_title

**Source:** 57:3-3.

Beltrami flow is the gauge potential.

**Verdict:** identification_not_established. A principal connection form reproduces vertical generators, whereas a horizontal tensorial field vanishes on them. The asserted eigenfield identification does not give the required bundle/domain maps.

**Premises/imports:** connection reproduction law; horizontal form domain; spectral operator.

**Repair and price:** Specify a map from the appropriate connection data into a linear spectral domain and prove that the resulting equation has the claimed interpretation.

**Review:** action_section_pending_review.md, section 3.

## af_connection_complement

**Source:** 57:4-6.

A principal connection determines an equivariant horizontal complement to the vertical distribution.

**Verdict:** valid_with_type_distinctions. An equivariant complement defines a principal connection. Its principal connection form, horizontal tensorial forms and local base gauge potentials are distinct objects.

**Premises/imports:** principal bundle; equivariant horizontal complement.

**Repair and price:** Specify which object the phrase gauge potential denotes at each step; retain the principal form's vertical reproduction law.

**Review:** action_section_pending_review.md, section 2.

## af_metric_forces_all

**Source:** 57:6-8.

An invariant metric makes the horizontal complement of a connection the literal orthogonal complement.

**Verdict:** false_as_general_claim. An invariant metric supplies an orthogonal connection but does not force every principal connection to use that complement.

**Premises/imports:** connection space; invariant metric.

**Repair and price:** Restrict the statement to the metric-induced connection; any claim of unique physical selection needs a further argument.

**Review:** action_section_pending_review.md, section 2.

## af_round_connection

**Source:** 57:7-8.

For the standard round Hopf connection the horizontal distribution is the contact distribution.

**Verdict:** valid_with_explicit_choice. The round metric defines an invariant orthogonal connection whose horizontal distribution equals the standard contact kernel. This describes a chosen connection, not all possible connections.

**Premises/imports:** round invariant metric; orthogonal connection.

**Repair and price:** State the metric and orthogonality choice explicitly; avoid using the existence of that connection as its uniqueness proof.

**Review:** action_section_pending_review.md, section 2.

## af_all_lifts_beltrami

**Source:** 57:9-9.

Horizontal lifts are the Beltrami flow lines.

**Verdict:** flow_identification_not_established. A rank-two horizontal distribution is not a single distinguished flow. A horizontal lift additionally depends on a base curve and initial point; no proof makes every such lift a Beltrami eigenflow.

**Premises/imports:** chosen connection; base curve and initial point; eigenvector field.

**Repair and price:** State and prove the particular correspondence, including admissible curves and eigenfield, or retain only ordinary horizontal-lift transport.

**Review:** action_section_pending_review.md, section 2.

## af_star_torsion_coexact

**Source:** 57:10-10.

Hodge duality sends the stated torsion to a coexact one-form.

**Verdict:** coexactness_not_established. Hodge duality alone does not make an arbitrary torsion form coexact, and the source changes between a frame-valued two-form and a scalar contact three-form.

**Premises/imports:** degree and coefficient bundle of torsion; differential constraints.

**Repair and price:** Specify the torsion type, contraction and Hodge domain, then prove the required coexactness and horizontality separately.

**Review:** action_section_pending_review.md, section 3.

## af_coclosed_horizontal

**Source:** 57:11-12.

The condition delta A = 0 means the one-form has no vertical component.

**Verdict:** false_as_printed. Coclosed or coexact does not mean horizontal. On the standard round S3 the Hopf contact form is coexact yet evaluates nontrivially on the vertical Reeb field. Delta A = 0 alone is coclosedness.

**Premises/imports:** Hodge decomposition; chosen round geometry; distinction between analytic and pointwise conditions.

**Repair and price:** Impose horizontality separately and define an invariant operator domain. Do not identify the space of coexact forms with a pointwise contact subbundle.

**Review:** action_section_pending_review.md, section 3.

**Bounded formal evidence:** GaugeIntroductionChecks.normalized_vector_not_horizontal. Checks the abstract normalized vertical-evaluation obstruction. Coexactness of the S3 Hopf form and its differential-geometric interpretation remain written.

## af_potential_resonances

**Source:** 57:12-15.

The eigenvalues of this one-form are resonant frequencies of the connection itself.

**Verdict:** identification_not_established. A principal connection form reproduces vertical generators, whereas a horizontal tensorial field vanishes on them. The asserted eigenfield identification does not give the required bundle/domain maps.

**Premises/imports:** connection reproduction law; horizontal form domain; spectral operator.

**Repair and price:** Specify a map from the appropriate connection data into a linear spectral domain and prove that the resulting equation has the claimed interpretation.

**Review:** action_section_pending_review.md, section 3.

## af_frame_title

**Source:** 57:16-16.

The coexact one-form bundle is the frame bundle.

**Verdict:** bundle_identification_fails. The Hopf associated unitary line frames are over S2; tangent frames and covectors of S3 have different bases, fibers and ranks. Proposition 4's valid line transport does not identify these bundles.

**Premises/imports:** base and fiber data; representation and rank; unitary versus full linear frames.

**Repair and price:** Give explicit maps between the specified bundles. Preserve the valid line-bundle construction without calling it gravitational-frame unification.

**Review:** action_section_pending_review.md, section 5.

## af_prop4_setup

**Source:** 57:17-19.

Take the associated Hermitian Hopf line bundle, a base curve and its horizontal lift through an initial point.

**Verdict:** valid_conditional. For the associated Hermitian line and chosen principal connection, horizontal lifts transport unitary frames; the derivative formula and loop endpoint describe covariant differentiation and holonomy. This does not identify tangent frames or Beltrami flow.

**Premises/imports:** associated Hermitian line bundle; unitary-frame identification; fixed connection and convention.

**Repair and price:** Retain the formulas with their bundle and sign conventions. Remove the unsupported extension to gravitational frames or all Beltrami flows.

**Review:** action_section_pending_review.md, section 4.

## af_prop4_transport

**Source:** 57:20-21.

Associated unitary frames are parallel transported by the horizontal lift.

**Verdict:** valid_conditional. For the associated Hermitian line and chosen principal connection, horizontal lifts transport unitary frames; the derivative formula and loop endpoint describe covariant differentiation and holonomy. This does not identify tangent frames or Beltrami flow.

**Premises/imports:** associated Hermitian line bundle; unitary-frame identification; fixed connection and convention.

**Repair and price:** Retain the formulas with their bundle and sign conventions. Remove the unsupported extension to gravitational frames or all Beltrami flows.

**Review:** action_section_pending_review.md, section 4.

## af_prop4_derivative

**Source:** 57:22-29.

The covariant derivative is the derivative of the section expressed in the horizontally transported frame.

**Verdict:** valid_conditional. For the associated Hermitian line and chosen principal connection, horizontal lifts transport unitary frames; the derivative formula and loop endpoint describe covariant differentiation and holonomy. This does not identify tangent frames or Beltrami flow.

**Premises/imports:** associated Hermitian line bundle; unitary-frame identification; fixed connection and convention.

**Repair and price:** Retain the formulas with their bundle and sign conventions. Remove the unsupported extension to gravitational frames or all Beltrami flows.

**Review:** action_section_pending_review.md, section 4.

## af_prop4_operations

**Source:** 57:30-32.

Parallel transport, covariant differentiation and holonomy are realized by horizontal lifts in the principal bundle.

**Verdict:** valid_conditional. For the associated Hermitian line and chosen principal connection, horizontal lifts transport unitary frames; the derivative formula and loop endpoint describe covariant differentiation and holonomy. This does not identify tangent frames or Beltrami flow.

**Premises/imports:** associated Hermitian line bundle; unitary-frame identification; fixed connection and convention.

**Repair and price:** Retain the formulas with their bundle and sign conventions. Remove the unsupported extension to gravitational frames or all Beltrami flows.

**Review:** action_section_pending_review.md, section 4.

## af_prop4_flow

**Source:** 57:31-32.

These horizontal lifts are Beltrami flow.

**Verdict:** flow_identification_not_established. A rank-two horizontal distribution is not a single distinguished flow. A horizontal lift additionally depends on a base curve and initial point; no proof makes every such lift a Beltrami eigenflow.

**Premises/imports:** chosen connection; base curve and initial point; eigenvector field.

**Repair and price:** State and prove the particular correspondence, including admissible curves and eigenfield, or retain only ordinary horizontal-lift transport.

**Review:** action_section_pending_review.md, section 2.

## af_prop4_transport_proof

**Source:** 57:33-35.

The horizontal-lift condition is the connection's parallel-transport rule.

**Verdict:** valid_conditional. For the associated Hermitian line and chosen principal connection, horizontal lifts transport unitary frames; the derivative formula and loop endpoint describe covariant differentiation and holonomy. This does not identify tangent frames or Beltrami flow.

**Premises/imports:** associated Hermitian line bundle; unitary-frame identification; fixed connection and convention.

**Repair and price:** Retain the formulas with their bundle and sign conventions. Remove the unsupported extension to gravitational frames or all Beltrami flows.

**Review:** action_section_pending_review.md, section 4.

## af_prop4_derivative_proof

**Source:** 57:35-36.

Covariant differentiation is the infinitesimal parallel-transport operation.

**Verdict:** valid_conditional. For the associated Hermitian line and chosen principal connection, horizontal lifts transport unitary frames; the derivative formula and loop endpoint describe covariant differentiation and holonomy. This does not identify tangent frames or Beltrami flow.

**Premises/imports:** associated Hermitian line bundle; unitary-frame identification; fixed connection and convention.

**Repair and price:** Retain the formulas with their bundle and sign conventions. Remove the unsupported extension to gravitational frames or all Beltrami flows.

**Review:** action_section_pending_review.md, section 4.

## af_prop4_holonomy

**Source:** 57:36-37.

Holonomy records the endpoint displacement of a horizontal lift of a closed base curve.

**Verdict:** valid_conditional. For the associated Hermitian line and chosen principal connection, horizontal lifts transport unitary frames; the derivative formula and loop endpoint describe covariant differentiation and holonomy. This does not identify tangent frames or Beltrami flow.

**Premises/imports:** associated Hermitian line bundle; unitary-frame identification; fixed connection and convention.

**Repair and price:** Retain the formulas with their bundle and sign conventions. Remove the unsupported extension to gravitational frames or all Beltrami flows.

**Review:** action_section_pending_review.md, section 4.

## af_prop4_beltrami_proof

**Source:** 57:37-38.

Those operations are all realized by Beltrami flow on the contact distribution.

**Verdict:** flow_identification_not_established. A rank-two horizontal distribution is not a single distinguished flow. A horizontal lift additionally depends on a base curve and initial point; no proof makes every such lift a Beltrami eigenflow.

**Premises/imports:** chosen connection; base curve and initial point; eigenvector field.

**Repair and price:** State and prove the particular correspondence, including admissible curves and eigenfield, or retain only ordinary horizontal-lift transport.

**Review:** action_section_pending_review.md, section 2.

## af_remark21_trivialization

**Source:** 57:39-40.

Left translation trivializes the cotangent bundle of SU(2) as S3 times its dual Lie algebra.

**Verdict:** valid_conditional. Left translation trivializes T*S3 on SU(2); parallelizability gives the displayed oriented orthonormal frame bundle and a chosen trivial spin lift.

**Premises/imports:** S3 identified with SU(2); orientation; metric and spin lift.

**Repair and price:** Keep the base and fiber data explicit. A cotangent section is a covector field, not a full frame.

**Review:** action_section_pending_review.md, section 5.

## af_remark21_frames

**Source:** 57:41-41.

The oriented orthonormal frame bundle and its chosen spin lift on S3 admit the stated product descriptions.

**Verdict:** valid_conditional. Left translation trivializes T*S3 on SU(2); parallelizability gives the displayed oriented orthonormal frame bundle and a chosen trivial spin lift.

**Premises/imports:** S3 identified with SU(2); orientation; metric and spin lift.

**Repair and price:** Keep the base and fiber data explicit. A cotangent section is a covector field, not a full frame.

**Review:** action_section_pending_review.md, section 5.

## af_remark21_coexact

**Source:** 57:42-42.

Coexact one-forms are sections of the dual contact distribution.

**Verdict:** false_as_printed. Coclosed or coexact does not mean horizontal. On the standard round S3 the Hopf contact form is coexact yet evaluates nontrivially on the vertical Reeb field. Delta A = 0 alone is coclosedness.

**Premises/imports:** Hodge decomposition; chosen round geometry; distinction between analytic and pointwise conditions.

**Repair and price:** Impose horizontality separately and define an invariant operator domain. Do not identify the space of coexact forms with a pointwise contact subbundle.

**Review:** action_section_pending_review.md, section 3.

**Bounded formal evidence:** GaugeIntroductionChecks.normalized_vector_not_horizontal. Checks the abstract normalized vertical-evaluation obstruction. Coexactness of the S3 Hopf form and its differential-geometric interpretation remain written.

## af_remark21_connection

**Source:** 57:43-43.

Those forms are the principal connection one-form.

**Verdict:** identification_not_established. A principal connection form reproduces vertical generators, whereas a horizontal tensorial field vanishes on them. The asserted eigenfield identification does not give the required bundle/domain maps.

**Premises/imports:** connection reproduction law; horizontal form domain; spectral operator.

**Repair and price:** Specify a map from the appropriate connection data into a linear spectral domain and prove that the resulting equation has the claimed interpretation.

**Review:** action_section_pending_review.md, section 3.

## af_remark21_frame_sections

**Source:** 57:43-44.

Those forms are also sections of the gravitational frame bundle by Proposition 4.

**Verdict:** bundle_identification_fails. The Hopf associated unitary line frames are over S2; tangent frames and covectors of S3 have different bases, fibers and ranks. Proposition 4's valid line transport does not identify these bundles.

**Premises/imports:** base and fiber data; representation and rank; unitary versus full linear frames.

**Repair and price:** Give explicit maps between the specified bundles. Preserve the valid line-bundle construction without calling it gravitational-frame unification.

**Review:** action_section_pending_review.md, section 5.

## af_remark21_masses

**Source:** 57:44-45.

The eigenvalues of the same dynamical field are particle masses.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_remark21_unification

**Source:** 57:45-47.

Gauge potential and gravitational frame field are sections of one bundle governed by one spectral equation.

**Verdict:** bundle_identification_fails. The Hopf associated unitary line frames are over S2; tangent frames and covectors of S3 have different bases, fibers and ranks. Proposition 4's valid line transport does not identify these bundles.

**Premises/imports:** base and fiber data; representation and rank; unitary versus full linear frames.

**Repair and price:** Give explicit maps between the specified bundles. Preserve the valid line-bundle construction without calling it gravitational-frame unification.

**Review:** action_section_pending_review.md, section 5.

## af_remark21_inseparability

**Source:** 57:47-50.

The dependence of a horizontal complement on the vertical distribution proves physical potential–field inseparability.

**Verdict:** physical_inference_not_established. A horizontal complement is defined relative to a vertical distribution. That geometric definition does not prove inseparability of physical potential and field or derive dynamical coupling.

**Premises/imports:** bundle projection; vertical/horizontal splitting; proposed physical meanings.

**Repair and price:** Supply the field/observable interpretation and dynamical coupling instead of treating the definition of a complement as a physical theorem.

**Review:** action_section_pending_review.md, section 5.

## af_hopf_tower

**Source:** 58:4-7.

The finite complex Hopf bundles have the indicated universal circle-bundle limit.

**Verdict:** valid_conditional. The standard finite complex Hopf bundle has the stated integral class; its universal circle-bundle construction is legitimate. Physical interpretation does not follow from that class alone.

**Premises/imports:** standard complex Hopf bundle; Chern-class convention.

**Repair and price:** Retain the topology and state separately the chosen connection, metric and physical map.

**Review:** action_section_pending_review.md, section 1.

## af_gauge_cross_sections

**Source:** 58:7-9.

Physical gauges are cross-sections on the total shell hierarchy and nested layers are principal gauge bundles.

**Verdict:** bundle_data_missing. A gauge choice is a local section of a specified principal projection. Saying cross-sections on total shells or nested layers does not specify the new principal bundles and their structure groups.

**Premises/imports:** principal projections; local trivializations; reductions.

**Repair and price:** Write the projections, group actions and transition data for every claimed layer.

**Review:** action_section_pending_review.md, section 6.

## af_gravity_topological

**Source:** 58:9-10.

Gravity emerges as a metric-independent topological theory on the total bundle.

**Verdict:** metric_independence_not_established. The Hodge norm depends on the metric: a fixed k-form norm integral scales by r^(m−2k) under g to r squared g. Making the metric induced does not remove its variation.

**Premises/imports:** Hodge metric; fixed form; metric scaling and admissible variations.

**Repair and price:** State the metric dependence and include induced metric variations, or prove a genuine metric-independent replacement.

**Review:** action_section_pending_review.md, section 13.

## af_gauge_reductions

**Source:** 58:10-10.

Physical gauge fields arise from subbundle reductions.

**Verdict:** derivation_not_established. The named physical theory needs fields, representations, symmetry breaking or a replacement, couplings and an observable interpretation in addition to the supplied algebra.

**Premises/imports:** physical field content; representations; action and observables.

**Repair and price:** Derive these items from stated premises or list them as supplied structure. A familiar notation is not that derivation.

**Review:** action_section_pending_review.md, section 21.

## af_twist_torsion

**Source:** 58:10-11.

Nontrivial fiber twist forces gravitational torsion.

**Verdict:** nonzero_torsion_inference_fails. Nonzero Hopf curvature or fiber holonomy does not force tangent torsion. The round metric with its Levi-Civita connection has zero frame torsion despite nonzero Hopf c1.

**Premises/imports:** soldering form; tangent connection; Hopf curvature distinguished from torsion.

**Repair and price:** Choose a connection with the claimed torsion and calculate it. State the additional choice and prove any relationship to Hopf data.

**Review:** action_section_pending_review.md, section 6.

## af_geometric_matter

**Source:** 58:11-11.

Matter is supplied by geometric modes of the tower.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_unified_bundle

**Source:** 58:12-13.

A unified so(2n+1) or spin(2n+1) connection on the lifted principal bundle is supplied.

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

## af_curvature_definition

**Source:** 58:14-14.

The curvature of a matrix-valued connection is F = dA + A wedge A.

**Verdict:** valid_conditional. F = dA + A wedge A is the standard local curvature formula for a matrix connection with its product convention fixed.

**Premises/imports:** matrix Lie algebra; local connection form; exterior matrix product.

**Repair and price:** Retain the formula and specify the bundle, representation and local/global interpretation.

**Review:** action_section_pending_review.md, section 6.

## af_connection_decomposition

**Source:** 58:15-15.

The unified connection splits into spin and internal components.

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

## af_overlap_torsion

**Source:** 58:15-16.

A nonzero spin/internal commutator induces torsion.

**Verdict:** nonzero_torsion_inference_fails. Nonzero Hopf curvature or fiber holonomy does not force tangent torsion. The round metric with its Levi-Civita connection has zero frame torsion despite nonzero Hopf c1.

**Premises/imports:** soldering form; tangent connection; Hopf curvature distinguished from torsion.

**Repair and price:** Choose a connection with the claimed torsion and calculate it. State the additional choice and prove any relationship to Hopf data.

**Review:** action_section_pending_review.md, section 6.

## af_forced_coframe

**Source:** 58:17-18.

The contact distribution forces the vielbein.

**Verdict:** uniqueness_not_established. A contact distribution does not select a coframe. A metric gives a Levi-Civita connection, while coframes retain orthogonal gauge freedom and other metric connections have contorsion freedom.

**Premises/imports:** metric; frame gauge; torsion constraint.

**Repair and price:** Specify the connection class and gauge equivalence. Derive any remaining induced data rather than calling them unique without conditions.

**Review:** action_section_pending_review.md, section 6.

## af_forced_spin

**Source:** 58:17-18.

The round metric forces the chosen spin connection.

**Verdict:** uniqueness_not_established. A contact distribution does not select a coframe. A metric gives a Levi-Civita connection, while coframes retain orthogonal gauge freedom and other metric connections have contorsion freedom.

**Premises/imports:** metric; frame gauge; torsion constraint.

**Repair and price:** Specify the connection class and gauge equivalence. Derive any remaining induced data rather than calling them unique without conditions.

**Review:** action_section_pending_review.md, section 6.

## af_torsion_definition

**Source:** 58:19-20.

Frame-valued torsion is de plus omega wedge e.

**Verdict:** valid_conditional. The displayed Cartan formula is the frame-valued torsion two-form for the stated coframe and connection.

**Premises/imports:** coframe or soldering form; connection on the same associated bundle.

**Repair and price:** Keep its coefficient type explicit and do not silently replace it by a scalar contact three-form.

**Review:** action_section_pending_review.md, section 6.

## af_holonomy_torsion

**Source:** 58:21-21.

Its nontrivial part follows from fiber holonomy.

**Verdict:** nonzero_torsion_inference_fails. Nonzero Hopf curvature or fiber holonomy does not force tangent torsion. The round metric with its Levi-Civita connection has zero frame torsion despite nonzero Hopf c1.

**Premises/imports:** soldering form; tangent connection; Hopf curvature distinguished from torsion.

**Repair and price:** Choose a connection with the claimed torsion and calculate it. State the additional choice and prove any relationship to Hopf data.

**Review:** action_section_pending_review.md, section 6.

## af_curvature_from_contact

**Source:** 58:21-22.

The spin curvature is therefore determined by contact geometry.

**Verdict:** uniqueness_not_established. A contact distribution does not select a coframe. A metric gives a Levi-Civita connection, while coframes retain orthogonal gauge freedom and other metric connections have contorsion freedom.

**Premises/imports:** metric; frame gauge; torsion constraint.

**Repair and price:** Specify the connection class and gauge equivalence. Derive any remaining induced data rather than calling them unique without conditions.

**Review:** action_section_pending_review.md, section 6.

## af_all_fields_masses

**Source:** 58:22-23.

Every physical field, particle and mass scale emerges intrinsically from this geometry.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_twelve_generators

**Source:** 58:25-26.

The preceding theorems force one frame connection carrying twelve Standard Model generators.

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

## af_hypercharge

**Source:** 58:27-29.

The Hopf circle and integral first Chern class determine the physical hypercharge generator and charge quantization.

**Verdict:** charge_bridge_not_established. Integral Chern data and a circle action do not alone select the Standard Model hypercharge assignments or their physical normalization.

**Premises/imports:** associated representations; charge convention; physical identification.

**Repair and price:** Supply the representation descent and normalization argument, reusing the earlier charge review and its bounded evidence.

**Review:** action_section_pending_review.md, section 7.

## af_pauli

**Source:** 58:30-31.

The half-Pauli matrices act on C2 and obey the stated Hermitian su(2) commutators.

**Verdict:** valid_conditional. The displayed Pauli/Gell-Mann relations and raising/lowering combinations are standard matrix identities in the Hermitian convention. They do not select physical sectors or their couplings.

**Premises/imports:** chosen matrices and factors of i; representation.

**Repair and price:** Keep the matrix identities; state the representation and physical assignment as separate claims.

**Review:** action_section_pending_review.md, section 7.

## af_weak_uniqueness

**Source:** 58:31-32.

SU(2) is the unique compact transitive group on S3 containing the Hopf circle.

**Verdict:** depends_on_unrepaired_group_claim. The earlier group-action review finds that the stated uniqueness/classification arguments need additional hypotheses and distinguish nested subgroups from independent factors.

**Premises/imports:** action category; transitivity and effectiveness; representation and inclusion.

**Repair and price:** Use the explicit restrictions and counterexamples in the earlier group review; provide a corrected classification before transferring it to physics.

**Review:** action_section_pending_review.md, section 7.

## af_charged_weak

**Source:** 58:32-33.

Charged weak generators are the raising/lowering combinations of the first two Pauli generators.

**Verdict:** valid_conditional. The displayed Pauli/Gell-Mann relations and raising/lowering combinations are standard matrix identities in the Hermitian convention. They do not select physical sectors or their couplings.

**Premises/imports:** chosen matrices and factors of i; representation.

**Repair and price:** Keep the matrix identities; state the representation and physical assignment as separate claims.

**Review:** action_section_pending_review.md, section 7.

## af_neutral_mixing

**Source:** 58:33-33.

The neutral weak and hypercharge fields mix into the physical Z and photon.

**Verdict:** derivation_not_established. The named physical theory needs fields, representations, symmetry breaking or a replacement, couplings and an observable interpretation in addition to the supplied algebra.

**Premises/imports:** physical field content; representations; action and observables.

**Repair and price:** Derive these items from stated premises or list them as supplied structure. A familiar notation is not that derivation.

**Review:** action_section_pending_review.md, section 21.

## af_gell_mann

**Source:** 58:34-35.

Half the Gell-Mann matrices act on C3 and obey the stated Hermitian su(3) commutators.

**Verdict:** valid_conditional. The displayed Pauli/Gell-Mann relations and raising/lowering combinations are standard matrix identities in the Hermitian convention. They do not select physical sectors or their couplings.

**Premises/imports:** chosen matrices and factors of i; representation.

**Repair and price:** Keep the matrix identities; state the representation and physical assignment as separate claims.

**Review:** action_section_pending_review.md, section 7.

## af_color_uniqueness

**Source:** 58:35-36.

SU(3) is the uniquely forced compact isometry group of S5 containing the prescribed SU(2).

**Verdict:** depends_on_unrepaired_group_claim. The earlier group-action review finds that the stated uniqueness/classification arguments need additional hypotheses and distinguish nested subgroups from independent factors.

**Premises/imports:** action category; transitivity and effectiveness; representation and inclusion.

**Repair and price:** Use the explicit restrictions and counterexamples in the earlier group review; provide a corrected classification before transferring it to physics.

**Review:** action_section_pending_review.md, section 7.

## af_cross_commutators

**Source:** 58:37-38.

All weak, color and hypercharge cross brackets vanish as a consequence of Killing-form orthogonality.

**Verdict:** stated_reason_insufficient. Distinct simple ideals commute because their bracket lies in their zero intersection. Killing orthogonality alone does not imply zero bracket, and a nested SU(2) in SU(3) is not an independent weak ideal.

**Premises/imports:** direct sum of ideals versus orthogonal vectors or nested subgroups.

**Repair and price:** Prove the ideal decomposition and embeddings; do not infer commutation from orthogonality alone.

**Review:** action_section_pending_review.md, section 7.

## af_sm_quotient

**Source:** 58:39-41.

The actual gauge group is the Z6 quotient, with nonzero obstruction (c1 mod 2, c1 mod 3).

**Verdict:** global_group_obstruction_unproved. The quotient group and the obstruction of a particular bundle require transition data and a lifting calculation. The pair of residues of a bare c1 label does not supply them.

**Premises/imports:** actual quotient principal bundle; obstruction classes; representations.

**Repair and price:** Construct the bundle, central identifications and obstruction, then show the physical representation descends.

**Review:** action_section_pending_review.md, section 7.

## af_action_title

**Source:** 59:3-6.

The proposed action is a single functional giving a topological unified theory with the Standard Model and gravity.

**Verdict:** action_not_yet_well_defined. The three-term display needs a scalar top-form integrand and a specified variational domain. The contact prefactor in Term I and uncontracted internal value in Term III obstruct that reading as printed.

**Premises/imports:** form degrees; invariant scalar contractions; independent fields and boundary conditions.

**Repair and price:** Repair those types explicitly, then define the functional and rederive its equations. Repairs do not by themselves prove uniqueness or the Standard Model.

**Review:** action_section_pending_review.md, section 8.

## af_action15

**Source:** 59:7-19.

Equation (15) proposes the sum of torsion norm, curvature norm and contact-curvature terms as a scalar action on the odd sphere.

**Verdict:** action_not_yet_well_defined. The three-term display needs a scalar top-form integrand and a specified variational domain. The contact prefactor in Term I and uncontracted internal value in Term III obstruct that reading as printed.

**Premises/imports:** form degrees; invariant scalar contractions; independent fields and boundary conditions.

**Repair and price:** Repair those types explicitly, then define the functional and rederive its equations. Repairs do not by themselves prove uniqueness or the Standard Model.

**Review:** action_section_pending_review.md, section 8.

## af_action15_torsion

**Source:** 59:11-12.

Term I is the contact one-form multiplied by the frame-torsion Hodge norm.

**Verdict:** wrong_form_degree. T^A wedge star T_A already has top degree m. Multiplication by the contact one-form gives degree m+1 if exterior multiplication is meant; otherwise the proposed scalar top-form product is undefined.

**Premises/imports:** alpha is the contact one-form; Hodge star on dimension m.

**Repair and price:** Use a separately named scalar coefficient or supply an explicit contraction. The source's prefactor explanation must also be corrected.

**Review:** action_section_pending_review.md, section 9.

## af_action15_curvature

**Source:** 59:13-14.

Term II is beta times the trace of F wedge star F.

**Verdict:** central_and_relative_scales_missing. The Killing form vanishes on an Abelian factor. Positive invariant central pairings and independent simple-factor scales remain; compact-simple uniqueness cannot fix all reductive gauge normalizations.

**Premises/imports:** reductive Lie algebra; invariant symmetric pairing; chosen central and simple-factor scales.

**Repair and price:** Specify these data and a physical normalization. A zero Abelian Killing form cannot produce a nonzero Maxwell norm.

**Review:** action_section_pending_review.md, section 11.

**Bounded formal evidence:** GaugeActionFoundationChecks.abelian_killing_zero, GaugeActionFoundationChecks.central_pairing_invariant, GaugeActionFoundationChecks.central_pairing_positive, GaugeActionFoundationChecks.central_pairing_not_killing_multiple. Checks Mathlib’s actual Abelian Killing form and a positive invariant central pairing; it does not formalize the full reductive classification or derive measured couplings.

## af_action15_contact

**Source:** 59:15-17.

Term III is gamma alpha wedge F wedge (d alpha)^(n−1), claimed to supply a scalar action.

**Verdict:** missing_scalar_contraction. For Lie-algebra-valued F the linear contact-curvature term remains Lie-algebra valued. An invariant linear functional annihilates brackets and vanishes on a bracket-spanned sector. No full matter interaction action follows.

**Premises/imports:** invariant linear functional or representation contraction; fields and their types.

**Repair and price:** Supply the scalar pairing and all matter fields. Changing to a quadratic curvature or matter pairing is a changed action, not a derivation of the printed one.

**Review:** action_section_pending_review.md, section 10.

**Bounded formal evidence:** GaugeActionFoundationChecks.invariant_linear_form_zero_of_bracket_span, GaugeActionFoundationChecks.matrix_commutator_trace_zero. The first theorem explicitly assumes that brackets span the Lie algebra; it does not prove the semisimple spanning theorem. The second checks finite real-matrix commutator trace. Bundle and action interpretation remain written.

## af_one_unknown

**Source:** 59:20-20.

Writing the functional with one connection means it is one equation with one unknown.

**Verdict:** variational_problem_ambiguous. The source alternates between independent fields and fields induced from contact data. Stationarity on an induced family does not imply stationarity under all independent variations; an action definition is not its Euler–Lagrange equation.

**Premises/imports:** independent variables; constraints or induced maps; admissible variations.

**Repair and price:** Specify the field domain and use the chain rule or constraints. Demonstrate the component equations under that choice.

**Review:** action_section_pending_review.md, section 8.

## af_connection_components

**Source:** 59:21-22.

The connection decomposes into spin, hypercharge, weak, color, SU(4) and SU(5) components along shells.

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

## af_one_variation

**Source:** 59:23-24.

Curvature and one variational equation govern all component dynamics.

**Verdict:** variational_problem_ambiguous. The source alternates between independent fields and fields induced from contact data. Stationarity on an induced family does not imply stationarity under all independent variations; an action definition is not its Euler–Lagrange equation.

**Premises/imports:** independent variables; constraints or induced maps; admissible variations.

**Repair and price:** Specify the field domain and use the chain rule or constraints. Demonstrate the component equations under that choice.

**Review:** action_section_pending_review.md, section 8.

## af_einstein_variation

**Source:** 59:24-25.

Variation with respect to the spin connection yields Einstein's theory.

**Verdict:** gravitational_equivalence_not_established. Teleparallel Einstein gravity uses a specified combination of three torsion contractions and a boundary relation, not an arbitrary plain torsion norm. The source has not established the claimed action equivalence and variations.

**Premises/imports:** soldering form; connection constraints; signature; contractions; boundary terms.

**Repair and price:** Derive the correct combination and Euler–Lagrange equations, and separately determine Newton and cosmological constants.

**Review:** action_section_pending_review.md, section 13.

## af_maxwell_qed_variation

**Source:** 59:25-26.

Variation with respect to the Abelian component yields Maxwell theory and quantum electrodynamics.

**Verdict:** quantum_theory_import_unpaid. A classical curvature functional does not establish quantum electrodynamics, quantum chromodynamics or their cited quantum properties. Matter, quantization, gauge treatment and the relevant calculation remain needed.

**Premises/imports:** matter representation; quantization and measure; interactions; physical observables.

**Repair and price:** State the limited classical result and supply the further quantum construction and calculations separately.

**Review:** action_section_pending_review.md, section 21.

## af_ym_variation

**Source:** 59:26-26.

The weak and color variations yield Yang–Mills dynamics.

**Verdict:** valid_form_only_conditionally. A chosen invariant curvature norm gives Yang–Mills theory, and its normalized Abelian restriction gives Maxwell theory. That conditional identity does not prove the printed derivative-square display or the full claimed matter theory.

**Premises/imports:** specified invariant pairing and fields; correct full curvature contraction; normalization.

**Repair and price:** Retain the conventional conditional calculation; verify the actual component expansion and physical field assignment.

**Review:** action_section_pending_review.md, section 14.

## af_electroweak_variation

**Source:** 59:27-27.

The weak plus hypercharge sector yields the full Glashow–Weinberg–Salam theory.

**Verdict:** derivation_not_established. The named physical theory needs fields, representations, symmetry breaking or a replacement, couplings and an observable interpretation in addition to the supplied algebra.

**Premises/imports:** physical field content; representations; action and observables.

**Repair and price:** Derive these items from stated premises or list them as supplied structure. A familiar notation is not that derivation.

**Review:** action_section_pending_review.md, section 21.

## af_qcd_variation

**Source:** 59:27-28.

The color sector yields quantum chromodynamics.

**Verdict:** quantum_theory_import_unpaid. A classical curvature functional does not establish quantum electrodynamics, quantum chromodynamics or their cited quantum properties. Matter, quantization, gauge treatment and the relevant calculation remain needed.

**Premises/imports:** matter representation; quantization and measure; interactions; physical observables.

**Repair and price:** State the limited classical result and supply the further quantum construction and calculations separately.

**Review:** action_section_pending_review.md, section 21.

## af_all_one_equation

**Source:** 59:28-29.

These theories have been derived as the expansion of one equation.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_observer_projection

**Source:** 59:30-33.

The observer receives higher-shell quarks, gluons and neutrinos by tangential projection to S3 times time.

**Verdict:** observer_bridge_supplied. Atomic observers, shell assignments, projection of bound states and the interpretation of the fiber as time are additional physical premises, not consequences of the named inclusions alone.

**Premises/imports:** observer composition; projection of fields and composites; time and signature map.

**Repair and price:** Construct the effective spacetime and observables, including projection dynamics, instead of identifying dimension from the proposed labels.

**Review:** action_section_pending_review.md, section 23.

## af_component_derivation

**Source:** 59:34-37.

Substitution and projection derive every displayed component term from the three-term action.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_native_symbols

**Source:** 59:38-39.

Every symbol in the Standard Model component display has an intrinsic origin in the theory.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_gaugefield_origin

**Source:** 59:39-40.

The displayed physical gauge fields are shell components of the unified connection.

**Verdict:** derivation_not_established. The named physical theory needs fields, representations, symmetry breaking or a replacement, couplings and an observable interpretation in addition to the supplied algebra.

**Premises/imports:** physical field content; representations; action and observables.

**Repair and price:** Derive these items from stated premises or list them as supplied structure. A familiar notation is not that derivation.

**Review:** action_section_pending_review.md, section 21.

## af_structure_constants

**Source:** 59:40-42.

The physical gauge structure constants are those of the shell isometry groups.

**Verdict:** depends_on_unrepaired_group_claim. The earlier group-action review finds that the stated uniqueness/classification arguments need additional hypotheses and distinguish nested subgroups from independent factors.

**Premises/imports:** action category; transitivity and effectiveness; representation and inclusion.

**Repair and price:** Use the explicit restrictions and counterexamples in the earlier group review; provide a corrected classification before transferring it to physics.

**Review:** action_section_pending_review.md, section 7.

## af_gamma_origin

**Source:** 59:42-43.

Dirac matrices and spin-half kinematics follow from the so(4) representation on S3.

**Verdict:** fermion_structure_not_derived. Cotangent modes and the occurrence of SU(2) representation labels do not by themselves give spinor dynamics, Clifford action or fermionic statistics. Peter–Weyl requires the actual field representation and transformation law.

**Premises/imports:** spin representation; Clifford map; kinetic operator; statistics.

**Repair and price:** Supply these structures and prove the correspondence to the proposed mode domain, with any added fields acknowledged.

**Review:** action_section_pending_review.md, section 16.

## af_chirality

**Source:** 59:43-44.

The factor 1 + gamma5 follows from reversal of contact orientation.

**Verdict:** orientation_argument_fails. On S3 reversing alpha leaves alpha wedge d alpha unchanged. The factor 1 + gamma5 also is not a normalized projector, although a vertex coefficient may absorb the factor two.

**Premises/imports:** orientation convention; Clifford chirality; projector normalization.

**Repair and price:** Derive chirality from the stated representation and action. Do not infer it solely from alpha changing sign.

**Review:** action_section_pending_review.md, section 16.

## af_couplings_origin

**Source:** 59:44-46.

All interaction strengths follow from eigenform overlaps and Killing normalizations, without free parameters.

**Verdict:** parameter_freedom_not_removed. Calling a coefficient a shell invariant or overlap does not calculate it or remove the choices of pairing, mode normalization, scale and physical matching.

**Premises/imports:** normalized modes; overlap definition; scale and units; matching convention.

**Repair and price:** Compute each coefficient with declared inputs and separate predictions from calibration and supplied normalizations.

**Review:** action_section_pending_review.md, section 22.

## af_fermion_origin

**Source:** 59:46-47.

The fermion fields are Beltrami modes without an additional spinor construction.

**Verdict:** fermion_structure_not_derived. Cotangent modes and the occurrence of SU(2) representation labels do not by themselves give spinor dynamics, Clifford action or fermionic statistics. Peter–Weyl requires the actual field representation and transformation law.

**Premises/imports:** spin representation; Clifford map; kinetic operator; statistics.

**Repair and price:** Supply these structures and prove the correspondence to the proposed mode domain, with any added fields acknowledged.

**Review:** action_section_pending_review.md, section 16.

## af_qcd_origin

**Source:** 59:48-48.

Term II and variation of the color component produce equation (16).

**Verdict:** valid_form_only_conditionally. A chosen invariant curvature norm gives Yang–Mills theory, and its normalized Abelian restriction gives Maxwell theory. That conditional identity does not prove the printed derivative-square display or the full claimed matter theory.

**Premises/imports:** specified invariant pairing and fields; correct full curvature contraction; normalization.

**Repair and price:** Retain the conventional conditional calculation; verify the actual component expansion and physical field assignment.

**Review:** action_section_pending_review.md, section 14.

## af_qcd_kinetic

**Source:** 59:49-49.

The printed gluon derivative-square term has the conventional Yang–Mills kinetic structure.

**Verdict:** missing_maxwell_cross_term. The displayed derivative square omits the cross contraction in −F squared/4. A symmetric nonzero derivative table gives F=0 while that square is nonzero. A gauge-fixed interpretation requires a stated gauge and compatible action.

**Premises/imports:** local derivative table; full curvature expansion; gauge and boundary conditions.

**Repair and price:** Restore the cross term or state and justify the gauge-fixed formulation, reconciling the later denial of gauge-fixing terms.

**Review:** action_section_pending_review.md, section 14.

**Bounded formal evidence:** GaugeActionFoundationChecks.derivative_square_not_maxwell. A two-by-two real derivative-table counterexample, not a formalization of the global gauge theory or all Lorentzian boundary terms. The compact pure-gauge example remains written.

## af_qcd_cubic

**Source:** 59:49-49.

The printed cubic gluon term has the claimed Yang–Mills coefficient and index contraction.

**Verdict:** component_coefficient_matches_under_stated_conventions. Independent curvature-square expansion reproduces this interaction coefficient and contraction with the declared real gauge components, invariant pairing, W+=(a-ib)/sqrt(2), W-=(a+ib)/sqrt(2), and neutral field N=sw*A+cw*Z. The missing quadratic kinetic cross term and claimed geometric origin remain separate issues.

**Premises/imports:** Normalized curvature F=dA+g[A,A]; Invariant internal pairing and fixed spacetime metric; Real classical gauge fields and the declared charged/neutral conventions.

**Repair and price:** Retain this coefficient. State the gauge/field normalization and restore or justify the missing quadratic cross contraction. Prove the physical projection and evaluate the claimed geometric couplings separately.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 2.

**Bounded formal evidence:** GaugeActionInteractionChecks.curvature_pair_expansion, GaugeActionInteractionChecks.antisymmetric_cross_sum. See [receipt](action_interaction_lean_receipt.json).

## af_qcd_quartic

**Source:** 59:49-49.

The printed quartic gluon term has the claimed Yang–Mills coefficient and index contraction.

**Verdict:** component_coefficient_matches_under_stated_conventions. Independent curvature-square expansion reproduces this interaction coefficient and contraction with the declared real gauge components, invariant pairing, W+=(a-ib)/sqrt(2), W-=(a+ib)/sqrt(2), and neutral field N=sw*A+cw*Z. The missing quadratic kinetic cross term and claimed geometric origin remain separate issues.

**Premises/imports:** Normalized curvature F=dA+g[A,A]; Invariant internal pairing and fixed spacetime metric; Real classical gauge fields and the declared charged/neutral conventions.

**Repair and price:** Retain this coefficient. State the gauge/field normalization and restore or justify the missing quadratic cross contraction. Prove the physical projection and evaluate the claimed geometric couplings separately.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 2.

**Bounded formal evidence:** GaugeActionInteractionChecks.curvature_pair_expansion. See [receipt](action_interaction_lean_receipt.json).

## af_ew_origin

**Source:** 60:3-3.

Term II and the weak/hypercharge variations produce the full electroweak display (17).

**Verdict:** derivation_not_established. The named physical theory needs fields, representations, symmetry breaking or a replacement, couplings and an observable interpretation in addition to the supplied algebra.

**Premises/imports:** physical field content; representations; action and observables.

**Repair and price:** Derive these items from stated premises or list them as supplied structure. A familiar notation is not that derivation.

**Review:** action_section_pending_review.md, section 21.

## af_w_kinetic

**Source:** 60:4-4.

The displayed W derivative-square expression is the required vector kinetic term.

**Verdict:** missing_maxwell_cross_term. The displayed derivative square omits the cross contraction in −F squared/4. A symmetric nonzero derivative table gives F=0 while that square is nonzero. A gauge-fixed interpretation requires a stated gauge and compatible action.

**Premises/imports:** local derivative table; full curvature expansion; gauge and boundary conditions.

**Repair and price:** Restore the cross term or state and justify the gauge-fixed formulation, reconciling the later denial of gauge-fixing terms.

**Review:** action_section_pending_review.md, section 14.

**Bounded formal evidence:** GaugeActionFoundationChecks.derivative_square_not_maxwell. A two-by-two real derivative-table counterexample, not a formalization of the global gauge theory or all Lorentzian boundary terms. The compact pure-gauge example remains written.

## af_w_mass

**Source:** 60:4-4.

The displayed W mass term follows from the torsion spectrum.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_z_kinetic

**Source:** 60:5-5.

The displayed Z derivative-square expression is the required vector kinetic term.

**Verdict:** missing_maxwell_cross_term. The displayed derivative square omits the cross contraction in −F squared/4. A symmetric nonzero derivative table gives F=0 while that square is nonzero. A gauge-fixed interpretation requires a stated gauge and compatible action.

**Premises/imports:** local derivative table; full curvature expansion; gauge and boundary conditions.

**Repair and price:** Restore the cross term or state and justify the gauge-fixed formulation, reconciling the later denial of gauge-fixing terms.

**Review:** action_section_pending_review.md, section 14.

**Bounded formal evidence:** GaugeActionFoundationChecks.derivative_square_not_maxwell. A two-by-two real derivative-table counterexample, not a formalization of the global gauge theory or all Lorentzian boundary terms. The compact pure-gauge example remains written.

## af_z_mass

**Source:** 60:5-5.

The Z mass coefficient follows as M squared divided by cos squared theta W.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_photon_kinetic

**Source:** 60:6-6.

The photon derivative-square expression is the Maxwell kinetic term.

**Verdict:** missing_maxwell_cross_term. The displayed derivative square omits the cross contraction in −F squared/4. A symmetric nonzero derivative table gives F=0 while that square is nonzero. A gauge-fixed interpretation requires a stated gauge and compatible action.

**Premises/imports:** local derivative table; full curvature expansion; gauge and boundary conditions.

**Repair and price:** Restore the cross term or state and justify the gauge-fixed formulation, reconciling the later denial of gauge-fixing terms.

**Review:** action_section_pending_review.md, section 14.

**Bounded formal evidence:** GaugeActionFoundationChecks.derivative_square_not_maxwell. A two-by-two real derivative-table counterexample, not a formalization of the global gauge theory or all Lorentzian boundary terms. The compact pure-gauge example remains written.

## af_zww_cubic

**Source:** 60:7-10.

The displayed ZWW derivative interactions have the conventional coefficients and contractions.

**Verdict:** component_coefficient_matches_under_stated_conventions. Independent curvature-square expansion reproduces this interaction coefficient and contraction with the declared real gauge components, invariant pairing, W+=(a-ib)/sqrt(2), W-=(a+ib)/sqrt(2), and neutral field N=sw*A+cw*Z. The missing quadratic kinetic cross term and claimed geometric origin remain separate issues.

**Premises/imports:** Normalized curvature F=dA+g[A,A]; Invariant internal pairing and fixed spacetime metric; Real classical gauge fields and the declared charged/neutral conventions.

**Repair and price:** Retain this coefficient. State the gauge/field normalization and restore or justify the missing quadratic cross contraction. Prove the physical projection and evaluate the claimed geometric couplings separately.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 3.

**Bounded formal evidence:** GaugeActionInteractionChecks.charged_pair_normalization, GaugeActionInteractionChecks.weak_cubic_pair, GaugeActionInteractionChecks.symmetrized_contraction, GaugeActionInteractionChecks.cubic_neutral_linear. See [receipt](action_interaction_lean_receipt.json).

## af_aww_cubic

**Source:** 60:11-14.

The displayed photon-WW derivative interactions have the conventional coefficients and contractions.

**Verdict:** component_coefficient_matches_under_stated_conventions. Independent curvature-square expansion reproduces this interaction coefficient and contraction with the declared real gauge components, invariant pairing, W+=(a-ib)/sqrt(2), W-=(a+ib)/sqrt(2), and neutral field N=sw*A+cw*Z. The missing quadratic kinetic cross term and claimed geometric origin remain separate issues.

**Premises/imports:** Normalized curvature F=dA+g[A,A]; Invariant internal pairing and fixed spacetime metric; Real classical gauge fields and the declared charged/neutral conventions.

**Repair and price:** Retain this coefficient. State the gauge/field normalization and restore or justify the missing quadratic cross contraction. Prove the physical projection and evaluate the claimed geometric couplings separately.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 3.

**Bounded formal evidence:** GaugeActionInteractionChecks.charged_pair_normalization, GaugeActionInteractionChecks.weak_cubic_pair, GaugeActionInteractionChecks.symmetrized_contraction, GaugeActionInteractionChecks.cubic_neutral_linear. See [receipt](action_interaction_lean_receipt.json).

## af_wwww_quartic

**Source:** 60:15-15.

The two four-W contractions have the conventional relative coefficients.

**Verdict:** component_coefficient_matches_under_stated_conventions. Independent curvature-square expansion reproduces this interaction coefficient and contraction with the declared real gauge components, invariant pairing, W+=(a-ib)/sqrt(2), W-=(a+ib)/sqrt(2), and neutral field N=sw*A+cw*Z. The missing quadratic kinetic cross term and claimed geometric origin remain separate issues.

**Premises/imports:** Normalized curvature F=dA+g[A,A]; Invariant internal pairing and fixed spacetime metric; Real classical gauge fields and the declared charged/neutral conventions.

**Repair and price:** Retain this coefficient. State the gauge/field normalization and restore or justify the missing quadratic cross contraction. Prove the physical projection and evaluate the claimed geometric couplings separately.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 3.

**Bounded formal evidence:** GaugeActionInteractionChecks.four_w_pair, GaugeActionInteractionChecks.symmetrized_contraction. See [receipt](action_interaction_lean_receipt.json).

## af_zzww_quartic

**Source:** 60:16-16.

The two ZZWW contractions have the conventional relative coefficients.

**Verdict:** component_coefficient_matches_under_stated_conventions. Independent curvature-square expansion reproduces this interaction coefficient and contraction with the declared real gauge components, invariant pairing, W+=(a-ib)/sqrt(2), W-=(a+ib)/sqrt(2), and neutral field N=sw*A+cw*Z. The missing quadratic kinetic cross term and claimed geometric origin remain separate issues.

**Premises/imports:** Normalized curvature F=dA+g[A,A]; Invariant internal pairing and fixed spacetime metric; Real classical gauge fields and the declared charged/neutral conventions.

**Repair and price:** Retain this coefficient. State the gauge/field normalization and restore or justify the missing quadratic cross contraction. Prove the physical projection and evaluate the claimed geometric couplings separately.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 3.

**Bounded formal evidence:** GaugeActionInteractionChecks.neutral_four_pair, GaugeActionInteractionChecks.neutral_quartic_mixing, GaugeActionInteractionChecks.symmetrized_contraction. See [receipt](action_interaction_lean_receipt.json).

## af_aaww_quartic

**Source:** 60:17-17.

The two photon-photon-WW contractions have the conventional relative coefficients.

**Verdict:** component_coefficient_matches_under_stated_conventions. Independent curvature-square expansion reproduces this interaction coefficient and contraction with the declared real gauge components, invariant pairing, W+=(a-ib)/sqrt(2), W-=(a+ib)/sqrt(2), and neutral field N=sw*A+cw*Z. The missing quadratic kinetic cross term and claimed geometric origin remain separate issues.

**Premises/imports:** Normalized curvature F=dA+g[A,A]; Invariant internal pairing and fixed spacetime metric; Real classical gauge fields and the declared charged/neutral conventions.

**Repair and price:** Retain this coefficient. State the gauge/field normalization and restore or justify the missing quadratic cross contraction. Prove the physical projection and evaluate the claimed geometric couplings separately.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 3.

**Bounded formal evidence:** GaugeActionInteractionChecks.neutral_four_pair, GaugeActionInteractionChecks.neutral_quartic_mixing, GaugeActionInteractionChecks.symmetrized_contraction. See [receipt](action_interaction_lean_receipt.json).

## af_azww_quartic

**Source:** 60:18-18.

The mixed photon-Z-WW contractions and Hermitian conjugate have the conventional coefficients.

**Verdict:** component_coefficient_matches_under_stated_conventions. Independent curvature-square expansion reproduces this interaction coefficient and contraction with the declared real gauge components, invariant pairing, W+=(a-ib)/sqrt(2), W-=(a+ib)/sqrt(2), and neutral field N=sw*A+cw*Z. The missing quadratic kinetic cross term and claimed geometric origin remain separate issues.

**Premises/imports:** Normalized curvature F=dA+g[A,A]; Invariant internal pairing and fixed spacetime metric; Real classical gauge fields and the declared charged/neutral conventions.

**Repair and price:** Retain this coefficient. State the gauge/field normalization and restore or justify the missing quadratic cross contraction. Prove the physical projection and evaluate the claimed geometric couplings separately.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 3.

**Bounded formal evidence:** GaugeActionInteractionChecks.neutral_four_pair, GaugeActionInteractionChecks.neutral_quartic_mixing, GaugeActionInteractionChecks.charged_pair_conjugation, GaugeActionInteractionChecks.symmetrized_contraction. See [receipt](action_interaction_lean_receipt.json).

## af_spectral_origin

**Source:** 60:19-19.

The shell bilinears (18) follow from the Beltrami operator.

**Verdict:** identification_not_established. A principal connection form reproduces vertical generators, whereas a horizontal tensorial field vanishes on them. The asserted eigenfield identification does not give the required bundle/domain maps.

**Premises/imports:** connection reproduction law; horizontal form domain; spectral operator.

**Repair and price:** Specify a map from the appropriate connection data into a linear spectral domain and prove that the resulting equation has the claimed interpretation.

**Review:** action_section_pending_review.md, section 3.

## af_shell_s1

**Source:** 60:20-25.

The S1 spectral bilinear supplies the photon and graviton.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_shell_s3

**Source:** 60:26-30.

Coexact one-forms on S3 supply leptons, W, Z and Higgs.

**Verdict:** fermion_structure_not_derived. Cotangent modes and the occurrence of SU(2) representation labels do not by themselves give spinor dynamics, Clifford action or fermionic statistics. Peter–Weyl requires the actual field representation and transformation law.

**Premises/imports:** spin representation; Clifford map; kinetic operator; statistics.

**Repair and price:** Supply these structures and prove the correspondence to the proposed mode domain, with any added fields acknowledged.

**Review:** action_section_pending_review.md, section 16.

## af_shell_s5

**Source:** 60:31-35.

Coexact two-forms on S5 supply quarks.

**Verdict:** adjoint_convention_incorrect_on_even_middle_degree. For even middle degree on S5/S9, unmodified star d is formally skew-adjoint under the standard conventions; a factor of i is needed for the self-adjoint version. The supplied positive-real mass interpretation is not automatic.

**Premises/imports:** degree parity; complexification; orientation; analytic domain.

**Repair and price:** Choose the correct adjoint convention and establish its spectrum and physical map; retain the distinction between the analytic theorem and bounded algebraic checks.

**Review:** action_section_pending_review.md, section 17.

**Bounded formal evidence:** GaugeFiveSphereObstructions.skew_inner_self_zero, GaugeFiveSphereObstructions.skew_real_eigenvalue_zero. Conditional inner-product algebra for a skew operator; does not formalize the Hodge integration-by-parts theorem or its analytic domain.

## af_shell_s7

**Source:** 60:36-40.

Coexact three-forms on S7 supply gluons.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_shell_s9

**Source:** 60:41-45.

Coexact four-forms on S9 supply neutrinos.

**Verdict:** adjoint_convention_incorrect_on_even_middle_degree. For even middle degree on S5/S9, unmodified star d is formally skew-adjoint under the standard conventions; a factor of i is needed for the self-adjoint version. The supplied positive-real mass interpretation is not automatic.

**Premises/imports:** degree parity; complexification; orientation; analytic domain.

**Repair and price:** Choose the correct adjoint convention and establish its spectrum and physical map; retain the distinction between the analytic theorem and bounded algebraic checks.

**Review:** action_section_pending_review.md, section 17.

**Bounded formal evidence:** GaugeFiveSphereObstructions.skew_inner_self_zero, GaugeFiveSphereObstructions.skew_real_eigenvalue_zero. Conditional inner-product algebra for a skew operator; does not formalize the Hodge integration-by-parts theorem or its analytic domain.

## af_interaction_origin

**Source:** 60:46-46.

The linear contact-curvature term supplies all interactions in equation (19).

**Verdict:** missing_scalar_contraction. For Lie-algebra-valued F the linear contact-curvature term remains Lie-algebra valued. An invariant linear functional annihilates brackets and vanishes on a bracket-spanned sector. No full matter interaction action follows.

**Premises/imports:** invariant linear functional or representation contraction; fields and their types.

**Repair and price:** Supply the scalar pairing and all matter fields. Changing to a quadratic curvature or matter pairing is a changed action, not a derivation of the printed one.

**Review:** action_section_pending_review.md, section 10.

**Bounded formal evidence:** GaugeActionFoundationChecks.invariant_linear_form_zero_of_bracket_span, GaugeActionFoundationChecks.matrix_commutator_trace_zero. The first theorem explicitly assumes that brackets span the Lie algebra; it does not prove the semisimple spanning theorem. The second checks finite real-matrix commutator trace. Bundle and action interpretation remain written.

## af_color_currents

**Source:** 60:47-47.

The displayed up and down quark color currents are derived from Term III.

**Verdict:** interaction_derivation_not_supplied. The displayed matter currents assume representations, spinors, flavor matrices and charges. Term III's uncontracted curvature and representation decomposition do not derive their coefficients.

**Premises/imports:** matter fields and representations; Clifford action; flavor and charge conventions.

**Repair and price:** Supply a scalar matter action and derive these currents and selection rules. Full coefficient comparison remains distinct from the type objection.

**Review:** action_section_pending_review.md, section 16.

## af_photon_currents

**Source:** 60:48-50.

The displayed charged-lepton and up/down photon currents are derived with the stated relative charges.

**Verdict:** interaction_derivation_not_supplied. The displayed matter currents assume representations, spinors, flavor matrices and charges. Term III's uncontracted curvature and representation decomposition do not derive their coefficients.

**Premises/imports:** matter fields and representations; Clifford action; flavor and charge conventions.

**Repair and price:** Supply a scalar matter action and derive these currents and selection rules. Full coefficient comparison remains distinct from the type objection.

**Review:** action_section_pending_review.md, section 16.

## af_z_neutrino

**Source:** 60:51-51.

The neutrino Z current has vector/axial coefficients (1,1) in the displayed convention.

**Verdict:** consistent_convention_not_origin_proof. The two printed lepton currents fix a consistent vector/axial convention. Their algebraic consistency does not derive them from the proposed geometric action.

**Premises/imports:** displayed lepton convention; charge and weak-isospin assignments.

**Repair and price:** Use this same convention when comparing the quark currents, and separately derive the couplings from the proposed action.

**Review:** action_section_pending_review.md, section 15.

**Bounded formal evidence:** GaugeActionFoundationChecks.neutral_lepton_convention. Exact coefficients in the convention fixed by the printed lepton currents; no physical field-theory derivation is asserted.

## af_z_electron

**Source:** 60:51-51.

The electron Z current has vector/axial coefficients (4 sin squared theta W − 1,−1).

**Verdict:** consistent_convention_not_origin_proof. The two printed lepton currents fix a consistent vector/axial convention. Their algebraic consistency does not derive them from the proposed geometric action.

**Premises/imports:** displayed lepton convention; charge and weak-isospin assignments.

**Repair and price:** Use this same convention when comparing the quark currents, and separately derive the couplings from the proposed action.

**Review:** action_section_pending_review.md, section 15.

**Bounded formal evidence:** GaugeActionFoundationChecks.neutral_lepton_convention. Exact coefficients in the convention fixed by the printed lepton currents; no physical field-theory derivation is asserted.

## af_z_up

**Source:** 60:52-52.

The up-quark Z current has vector/axial coefficients (4 sin squared theta W / 3 − 1,1).

**Verdict:** printed_vector_coefficient_mismatch. In the convention fixed by the source's lepton currents, the up-quark pair should be (1−8s/3,1), where s=sin squared theta W. The printed vector coefficient is 4s/3−1; its axial coefficient does match.

**Premises/imports:** source lepton convention; t3=1/2; q=2/3.

**Repair and price:** Correct the vector coefficient or supply a consistent alternative convention for every current. A mere gamma5 reversal does not repair the display.

**Review:** action_section_pending_review.md, section 15.

**Bounded formal evidence:** GaugeActionFoundationChecks.neutral_quark_coefficients. Checks the expected up/down pairs in the same supplied isospin/charge convention. The up vector comparison is written; its axial coefficient agrees.

## af_z_down

**Source:** 60:52-52.

The down-quark Z current has vector/axial coefficients (1 − 2 sin squared theta W / 3,1).

**Verdict:** printed_current_mismatch. The same convention gives down-quark coefficients (−1+4s/3,−1). The printed pair (1−2s/3,1) disagrees, including an axial sign that cannot be repaired by one common axial convention for both quarks.

**Premises/imports:** source lepton convention; t3=−1/2; q=−1/3.

**Repair and price:** Correct the current consistently across the display and derive it from the stated field representation.

**Review:** action_section_pending_review.md, section 15.

**Bounded formal evidence:** GaugeActionFoundationChecks.neutral_quark_coefficients, GaugeActionFoundationChecks.printed_down_current_ne, GaugeActionFoundationChecks.common_axial_convention_cannot_repair. Checks coefficient mismatch and the inability of one common axial convention to repair both quark currents; assumes the stated convention and isospin/charge assignments.

## af_wplus_currents

**Source:** 60:53-53.

The W-plus matter currents contain the displayed PMNS and CKM factors and chirality structure.

**Verdict:** interaction_derivation_not_supplied. The displayed matter currents assume representations, spinors, flavor matrices and charges. Term III's uncontracted curvature and representation decomposition do not derive their coefficients.

**Premises/imports:** matter fields and representations; Clifford action; flavor and charge conventions.

**Repair and price:** Supply a scalar matter action and derive these currents and selection rules. Full coefficient comparison remains distinct from the type objection.

**Review:** action_section_pending_review.md, section 16.

## af_wminus_currents

**Source:** 60:54-54.

The W-minus currents are the displayed conjugate-flavor counterparts.

**Verdict:** interaction_derivation_not_supplied. The displayed matter currents assume representations, spinors, flavor matrices and charges. Term III's uncontracted curvature and representation decomposition do not derive their coefficients.

**Premises/imports:** matter fields and representations; Clifford action; flavor and charge conventions.

**Repair and price:** Supply a scalar matter action and derive these currents and selection rules. Full coefficient comparison remains distinct from the type objection.

**Review:** action_section_pending_review.md, section 16.

## af_hww

**Source:** 60:55-55.

Term III produces the displayed HWW coupling.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_hzz

**Source:** 60:55-55.

Term III produces the displayed HZZ coupling.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_hhww

**Source:** 60:56-56.

Term III produces the displayed HHWW coupling.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_hhzz

**Source:** 60:56-56.

Term III produces the displayed HHZZ coupling.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_hhh

**Source:** 60:57-57.

Term III produces the cubic Higgs self-coupling.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_hhhh

**Source:** 60:57-57.

Term III produces the quartic Higgs self-coupling.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_hfermions

**Source:** 60:58-61.

Term III produces all displayed Higgs–fermion couplings.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_gravity_variations

**Source:** 60:62-62.

Independent spin-connection and vielbein variations of Term I give the gravitational display.

**Verdict:** variational_problem_ambiguous. The source alternates between independent fields and fields induced from contact data. Stationarity on an induced family does not imply stationarity under all independent variations; an action definition is not its Euler–Lagrange equation.

**Premises/imports:** independent variables; constraints or induced maps; admissible variations.

**Repair and price:** Specify the field domain and use the chain rule or constraints. Demonstrate the component equations under that choice.

**Review:** action_section_pending_review.md, section 8.

## af_einstein_hilbert

**Source:** 60:63-63.

Term I gives the Einstein–Hilbert density with derived G and holonomy cosmological constant.

**Verdict:** gravitational_equivalence_not_established. Teleparallel Einstein gravity uses a specified combination of three torsion contractions and a boundary relation, not an arbitrary plain torsion norm. The source has not established the claimed action equivalence and variations.

**Premises/imports:** soldering form; connection constraints; signature; contractions; boundary terms.

**Repair and price:** Derive the correct combination and Euler–Lagrange equations, and separately determine Newton and cosmological constants.

**Review:** action_section_pending_review.md, section 13.

## af_higher_gauge_origin

**Source:** 61:3-4.

Variations of the SU(4) and SU(5) components produce the displayed Yang–Mills kinetic terms (21).

**Verdict:** valid_form_only_conditionally. A chosen invariant curvature norm gives Yang–Mills theory, and its normalized Abelian restriction gives Maxwell theory. That conditional identity does not prove the printed derivative-square display or the full claimed matter theory.

**Premises/imports:** specified invariant pairing and fields; correct full curvature contraction; normalization.

**Repair and price:** Retain the conventional conditional calculation; verify the actual component expansion and physical field assignment.

**Review:** action_section_pending_review.md, section 14.

## af_identical_sm

**Source:** 61:5-7.

The expanded variational equation contains every Standard Model term with identical structure.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_no_free_parameters

**Source:** 61:7-8.

Every coefficient is a geometric invariant and there are no free parameters.

**Verdict:** parameter_freedom_not_removed. Calling a coefficient a shell invariant or overlap does not calculate it or remove the choices of pairing, mode normalization, scale and physical matching.

**Premises/imports:** normalized modes; overlap definition; scale and units; matching convention.

**Repair and price:** Compute each coefficient with declared inputs and separate predictions from calibration and supplied normalizations.

**Review:** action_section_pending_review.md, section 22.

## af_enhanced_gravity

**Source:** 61:9-9.

The same action adds gravity from its torsion term.

**Verdict:** gravitational_equivalence_not_established. Teleparallel Einstein gravity uses a specified combination of three torsion contractions and a boundary relation, not an arbitrary plain torsion norm. The source has not established the claimed action equivalence and variations.

**Premises/imports:** soldering form; connection constraints; signature; contractions; boundary terms.

**Repair and price:** Derive the correct combination and Euler–Lagrange equations, and separately determine Newton and cosmological constants.

**Review:** action_section_pending_review.md, section 13.

## af_mass_replacement

**Source:** 61:10-10.

The Beltrami mass operator replaces the Higgs mass-generation mechanism.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_cp_resolution_summary

**Source:** 61:11-11.

Vanishing second Chern class makes theta identically zero and solves strong CP.

**Verdict:** strong_cp_inference_fails. For a line bundle c2=0 does not imply Tr(F wedge F)=0; the rank-one Chern-Weil cancellation includes the square of Tr F. A color bundle is separate, and a vanishing integral does not set its coefficient theta to zero.

**Premises/imports:** line versus color bundle; characteristic-form conventions; physical theta including mass phases.

**Repair and price:** Specify the color bundle and quantum CP parameter, then prove its vanishing. Retain only the valid rank-one Chern-class fact.

**Review:** action_section_pending_review.md, section 18.

## af_middle_degree

**Source:** 61:12-13.

The shell Beltrami operator acts on coexact middle-degree n-forms on dimension 2n+1.

**Verdict:** domain_requires_definition. Star d preserves form degree on dimension 2n+1 at degree n by degree arithmetic. The rank of a contact distribution does not by itself define the coexact analytic domain or identify it with horizontal forms.

**Premises/imports:** degree calculation; coexact subspace; bundle representation; Sobolev domain.

**Repair and price:** Define the operator and closed domain, prove invariance and distinguish the coexact condition from pointwise horizontality.

**Review:** action_section_pending_review.md, section 17.

## af_spectrum_particles

**Source:** 61:13-15.

The absolute values of the shell eigenvalues give the listed particle masses.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_zero_gluons

**Source:** 61:14-15.

The coexact S7 Beltrami modes have zero eigenvalue and describe confined gluons.

**Verdict:** zero_mode_claim_requires_different_operator. For the ordinary coexact curl on the round odd sphere, a zero eigenform is closed and coclosed and hence harmonic; the relevant middle cohomology vanishes. A nonzero zero-mode claim requires a different operator or perturbation.

**Premises/imports:** ordinary Hodge theory; coexact middle-degree domain; specified torsion perturbation.

**Repair and price:** Give the altered operator and prove the zero modes. Do not use confinement as a substitute for that spectral calculation.

**Review:** action_section_pending_review.md, section 22.

## af_universal_mass_formula

**Source:** 61:15-16.

Theorem 41 supplies every eigenvalue through one universal mass formula.

**Verdict:** depends_on_unresolved_spectral_and_calibration_steps. The later mass and calibration reviews separate determinant calculations, scale choices, shell labels and measured masses. Invoking the universal formula does not close those bridges.

**Premises/imports:** correct spectrum and regularization; determinant-to-mass map; calibration inputs.

**Repair and price:** Resolve those steps against the later exact replays and state the remaining supplied inputs.

**Review:** action_section_pending_review.md, section 22.

## af_threshold

**Source:** 61:16-16.

The intrinsic torsion threshold is v = 246220 MeV.

**Verdict:** parameter_freedom_not_removed. Calling a coefficient a shell invariant or overlap does not calculate it or remove the choices of pairing, mode normalization, scale and physical matching.

**Premises/imports:** normalized modes; overlap definition; scale and units; matching convention.

**Repair and price:** Compute each coefficient with declared inputs and separate predictions from calibration and supplied normalizations.

**Review:** action_section_pending_review.md, section 22.

## af_no_yukawa_no_scalar

**Source:** 61:17-17.

Mass generation needs neither Yukawa couplings nor a scalar mediator.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_conventional_fermion

**Source:** 61:18-20.

The conventional broken-phase fermion action has kinetic and mass terms, with masses arising through Higgs Yukawa couplings.

**Verdict:** conventional_context_with_scope. The schematic split describes ordinary broken-phase fermion kinetic and Yukawa-generated mass terms. It supplies comparison context, not evidence that the proposed Beltrami action reproduces them.

**Premises/imports:** broken-phase convention; stated Standard Model field content.

**Repair and price:** Keep the comparison's scope explicit and verify the proposed replacement separately.

**Review:** action_section_pending_review.md, section 16.

## af_bt_kinetic_mass

**Source:** 61:20-23.

The torsion-shifted Beltrami bilinear provides both fermion kinetic and mass terms.

**Verdict:** fermion_structure_not_derived. Cotangent modes and the occurrence of SU(2) representation labels do not by themselves give spinor dynamics, Clifford action or fermionic statistics. Peter–Weyl requires the actual field representation and transformation law.

**Premises/imports:** spin representation; Clifford map; kinetic operator; statistics.

**Repair and price:** Supply these structures and prove the correspondence to the proposed mode domain, with any added fields acknowledged.

**Review:** action_section_pending_review.md, section 16.

## af_peter_weyl_spin

**Source:** 61:24-26.

Peter–Weyl on SU(2) supplies spin-half fermion kinematics without a spinor-bundle construction.

**Verdict:** fermion_structure_not_derived. Cotangent modes and the occurrence of SU(2) representation labels do not by themselves give spinor dynamics, Clifford action or fermionic statistics. Peter–Weyl requires the actual field representation and transformation law.

**Premises/imports:** spin representation; Clifford map; kinetic operator; statistics.

**Repair and price:** Supply these structures and prove the correspondence to the proposed mode domain, with any added fields acknowledged.

**Review:** action_section_pending_review.md, section 16.

## af_wz_spectrum

**Source:** 61:27-27.

The W and Z masses and their cosine relation are intrinsic S3 eigenvalues.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_c1_torsion

**Source:** 61:28-28.

Nonzero first Chern class forces the intrinsic torsion alpha wedge d alpha.

**Verdict:** inference_not_established. Nonzero Chern class fixes a cohomology class, not pointwise contact for every connection. Adding a pulled-back base one-form changes curvature without changing the class and can destroy pointwise contact.

**Premises/imports:** specified principal connection; nondegenerate curvature at every base point.

**Repair and price:** Choose and justify the canonical connection or impose nondegeneracy. Do not promote its contact property to a consequence of c1 alone.

**Review:** action_section_pending_review.md, section 19.

## af_mixing_cycles

**Source:** 61:29-30.

CKM and PMNS matrices are intersection-form overlaps of admissible CP4 cycles.

**Verdict:** depends_on_unrepaired_flavor_map. Intersection numbers and common fiber phases do not by themselves derive normalized physical mixing matrices or nontrivial rephasing-invariant CP violation. The later flavor review records the required distinctions.

**Premises/imports:** flavor basis; normalized overlap map; independent relative phases; observables.

**Repair and price:** Construct the matrices and calculate invariant observables using the later bounded checks; identify any calibrated inputs.

**Review:** action_section_pending_review.md, section 22.

**Bounded formal evidence:** GaugeFlavorPhaseObstructions.shared_phase_mixing_quartet_zero. Conditional finite-matrix common-phase obstruction. No full construction of physical mixing from the manuscript’s geometry is formalized.

## af_cp_phases

**Source:** 61:30-31.

Fiber holonomy phases produce physical CP violation.

**Verdict:** depends_on_unrepaired_flavor_map. Intersection numbers and common fiber phases do not by themselves derive normalized physical mixing matrices or nontrivial rephasing-invariant CP violation. The later flavor review records the required distinctions.

**Premises/imports:** flavor basis; normalized overlap map; independent relative phases; observables.

**Repair and price:** Construct the matrices and calculate invariant observables using the later bounded checks; identify any calibrated inputs.

**Review:** action_section_pending_review.md, section 22.

**Bounded formal evidence:** GaugeFlavorPhaseObstructions.shared_phase_mixing_quartet_zero. Conditional finite-matrix common-phase obstruction. No full construction of physical mixing from the manuscript’s geometry is formalized.

## af_weinberg_ratio

**Source:** 61:32-32.

The weak mixing angle is fixed by the ratio of S1 and S3 normalizations.

**Verdict:** parameter_freedom_not_removed. Calling a coefficient a shell invariant or overlap does not calculate it or remove the choices of pairing, mode normalization, scale and physical matching.

**Premises/imports:** normalized modes; overlap definition; scale and units; matching convention.

**Repair and price:** Compute each coefficient with declared inputs and separate predictions from calibration and supplied normalizations.

**Review:** action_section_pending_review.md, section 22.

## af_higgs_scalar

**Source:** 61:33-34.

The lowest scalar Beltrami resonance on S3 is the Higgs.

**Verdict:** scalar_mode_map_missing. The stated S3 operator acts on coexact one-forms. A scalar resonance cannot be inserted as a zero-form eigenmode of that unchanged domain without a defined map.

**Premises/imports:** operator domain; scalar representation; mode-to-field map.

**Repair and price:** Supply the map and scalar kinetic action. A representation label alone does not make the domains identical.

**Review:** action_section_pending_review.md, section 16.

## af_higgs_unprivileged

**Source:** 61:33-34.

This Higgs mode has no special role in mass generation.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_higgs_gauge_overlaps

**Source:** 61:34-36.

All displayed Higgs–vector couplings are fixed Term III eigenform overlaps.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_higgs_self_overlaps

**Source:** 61:36-37.

Triple and quartic scalar-mode overlaps fix the Higgs self-couplings.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_higgs_fermion_overlaps

**Source:** 61:37-39.

Higgs–fermion couplings are three-mode overlaps on S3.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_higgs_prediction

**Source:** 61:39-40.

Equality of the Higgs–fermion coupling to m_f/v is offered as a prediction to be evaluated, not an assumption.

**Verdict:** open_prediction_not_verified. The source explicitly offers equality to m_f/v as a prediction rather than an assumption. It must therefore remain unevaluated until the geometric coupling is independently computed.

**Premises/imports:** fully normalized overlap calculation; independent mass and v inputs.

**Repair and price:** Calculate both sides with stated inputs. Preserve the source's prediction status instead of accusing it of assuming the equality.

**Review:** action_section_pending_review.md, section 22.

## af_higgs_all_determined

**Source:** 61:41-41.

All Higgs coefficients are already determined by shell geometry.

**Verdict:** parameter_freedom_not_removed. Calling a coefficient a shell invariant or overlap does not calculate it or remove the choices of pairing, mode normalization, scale and physical matching.

**Premises/imports:** normalized modes; overlap definition; scale and units; matching convention.

**Repair and price:** Compute each coefficient with declared inputs and separate predictions from calibration and supplied normalizations.

**Review:** action_section_pending_review.md, section 22.

## af_strong_cp_context

**Source:** 61:42-43.

The source reports a conventional theta density and an experimental bound |theta| < 10^−10.

**Verdict:** empirical_comparison_not_certified. The occurrence records an asserted experimental agreement or numerical scale. It is not certified by its repetition; the observable definition, source date, convention and uncertainty need a targeted comparison.

**Premises/imports:** specified observable; experimental source and date; units and uncertainty.

**Repair and price:** Use the existing numerical reviews where applicable and complete any remaining comparison. Do not treat an order-of-magnitude assertion as a measurement.

**Review:** action_section_pending_review.md, section 23.

## af_u1_unified

**Source:** 61:44-44.

The unified bundle has U(1) structure group.

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

## af_line_chern

**Source:** 61:45-45.

For a complex line bundle all Chern classes of degree above c1 vanish.

**Verdict:** valid_conditional. A complex rank-one bundle has no Chern classes above the first. This does not make every higher curvature polynomial zero or identify the line with a color bundle.

**Premises/imports:** complex line bundle; total Chern class convention.

**Repair and price:** Retain the rank-one fact while separating Chern characters, powers of c1 and non-Abelian characteristic classes.

**Review:** action_section_pending_review.md, section 18.

## af_color_chern_number

**Source:** 62:3-5.

The color integral Tr(G wedge G) is the second Chern number of that same U(1) bundle.

**Verdict:** strong_cp_inference_fails. For a line bundle c2=0 does not imply Tr(F wedge F)=0; the rank-one Chern-Weil cancellation includes the square of Tr F. A color bundle is separate, and a vanishing integral does not set its coefficient theta to zero.

**Premises/imports:** line versus color bundle; characteristic-form conventions; physical theta including mass phases.

**Repair and price:** Specify the color bundle and quantum CP parameter, then prove its vanishing. Retain only the valid rank-one Chern-class fact.

**Review:** action_section_pending_review.md, section 18.

## af_theta_zero

**Source:** 62:6-7.

Vanishing of that integral forces the theta coefficient to vanish and removes strong CP.

**Verdict:** strong_cp_inference_fails. For a line bundle c2=0 does not imply Tr(F wedge F)=0; the rank-one Chern-Weil cancellation includes the square of Tr F. A color bundle is separate, and a vanishing integral does not set its coefficient theta to zero.

**Premises/imports:** line versus color bundle; characteristic-form conventions; physical theta including mass phases.

**Repair and price:** Specify the color bundle and quantum CP parameter, then prove its vanishing. Retain only the valid rank-one Chern-class fact.

**Review:** action_section_pending_review.md, section 18.

## af_gravity_constants

**Source:** 62:8-8.

Term I derives scalar curvature, Newton's constant and the cosmological constant.

**Verdict:** gravitational_equivalence_not_established. Teleparallel Einstein gravity uses a specified combination of three torsion contractions and a boundary relation, not an arbitrary plain torsion norm. The source has not established the claimed action equivalence and variations.

**Premises/imports:** soldering form; connection constraints; signature; contractions; boundary terms.

**Repair and price:** Derive the correct combination and Euler–Lagrange equations, and separately determine Newton and cosmological constants.

**Review:** action_section_pending_review.md, section 13.

## af_beyond_sm

**Source:** 62:9-10.

Gravity, SU(4), SU(5), torsion mass generation and the Beltrami operator extend the conventional Standard Model.

**Verdict:** derivation_not_established. The named physical theory needs fields, representations, symmetry breaking or a replacement, couplings and an observable interpretation in addition to the supplied algebra.

**Premises/imports:** physical field content; representations; action and observables.

**Repair and price:** Derive these items from stated premises or list them as supplied structure. A familiar notation is not that derivation.

**Review:** action_section_pending_review.md, section 21.

## af_no_yukawas

**Source:** 62:11-11.

The proposed action contains no Yukawa couplings.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_no_scalar_potential

**Source:** 62:11-12.

The proposed action contains no symmetry-breaking scalar potential.

**Verdict:** scalar_interactions_not_derived. A scalar Higgs mode and its cubic, quartic and fermion interactions need an explicit map and scalar action. A fixed-alpha term linear in F is at most quadratic when connection components enter linearly.

**Premises/imports:** scalar-mode map; field dependence; invariant matter contractions.

**Repair and price:** Define the scalar variable and mode maps, then calculate each coupling. Additional nonlinear fields or pairings change the derivation and must be priced.

**Review:** action_section_pending_review.md, section 16.

## af_no_goldstones

**Source:** 62:12-13.

The proposed action has no Goldstone sector.

**Verdict:** derivation_not_established. The named physical theory needs fields, representations, symmetry breaking or a replacement, couplings and an observable interpretation in addition to the supplied algebra.

**Premises/imports:** physical field content; representations; action and observables.

**Repair and price:** Derive these items from stated premises or list them as supplied structure. A familiar notation is not that derivation.

**Review:** action_section_pending_review.md, section 21.

## af_no_ghosts_gaugefix

**Source:** 62:13-14.

The proposed formulation needs no Faddeev–Popov ghosts or gauge-fixing terms.

**Verdict:** classical_absence_not_quantum_solution. Ghost fields are not required in the ungauge-fixed classical action. Their absence does not establish a quantum theory without gauge fixing or resolve the displayed kinetic-term mismatch.

**Premises/imports:** classical versus quantized formulation; gauge redundancy; measure.

**Repair and price:** Specify the quantization and gauge treatment; reconcile it with the component display. Do not call classical ghost absence itself a defect.

**Review:** action_section_pending_review.md, section 21.

## af_no_spinor_bundle

**Source:** 62:14-14.

The theory needs no external spinor bundle.

**Verdict:** fermion_structure_not_derived. Cotangent modes and the occurrence of SU(2) representation labels do not by themselves give spinor dynamics, Clifford action or fermionic statistics. Peter–Weyl requires the actual field representation and transformation law.

**Premises/imports:** spin representation; Clifford map; kinetic operator; statistics.

**Repair and price:** Supply these structures and prove the correspondence to the proposed mode domain, with any added fields acknowledged.

**Review:** action_section_pending_review.md, section 16.

## af_torsion_mass_shift

**Source:** 62:14-15.

Torsion eigenvalue shifts replace scalar-condensate mass generation.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_canonical_contact

**Source:** 62:17-18.

The standard Hopf contact form has nonzero top contact power.

**Verdict:** valid_conditional. The standard normalized Hopf connection has nonzero top contact power, its kernel is the contact distribution, and that power fixes an orientation.

**Premises/imports:** standard Hopf form; fixed normalization.

**Repair and price:** Retain this conditional construction; distinguish it from a uniqueness result over all connections.

**Review:** action_section_pending_review.md, section 19.

## af_orientation

**Source:** 62:19-19.

The top contact form fixes an orientation.

**Verdict:** valid_conditional. The standard normalized Hopf connection has nonzero top contact power, its kernel is the contact distribution, and that power fixes an orientation.

**Premises/imports:** standard Hopf form; fixed normalization.

**Repair and price:** Retain this conditional construction; distinguish it from a uniqueness result over all connections.

**Review:** action_section_pending_review.md, section 19.

## af_contact_kernel

**Source:** 62:19-20.

The contact distribution is the kernel of alpha.

**Verdict:** valid_conditional. The standard normalized Hopf connection has nonzero top contact power, its kernel is the contact distribution, and that power fixes an orientation.

**Premises/imports:** standard Hopf form; fixed normalization.

**Repair and price:** Retain this conditional construction; distinguish it from a uniqueness result over all connections.

**Review:** action_section_pending_review.md, section 19.

## af_curl_definition

**Source:** 62:21-26.

The generalized Beltrami operator is star d restricted to the stated horizontal sector.

**Verdict:** domain_requires_definition. Star d preserves form degree on dimension 2n+1 at degree n by degree arithmetic. The rank of a contact distribution does not by itself define the coexact analytic domain or identify it with horizontal forms.

**Premises/imports:** degree calculation; coexact subspace; bundle representation; Sobolev domain.

**Repair and price:** Define the operator and closed domain, prove invariance and distinguish the coexact condition from pointwise horizontality.

**Review:** action_section_pending_review.md, section 17.

## af_curl_elliptic

**Source:** 62:27-27.

This operator is elliptic on the stated L2 domain.

**Verdict:** full_operator_not_elliptic_as_stated. Unrestricted star d has an exact-form kernel in its symbol and is not elliptic as a full form operator. A constrained coexact spectral problem requires its own precise analytic statement.

**Premises/imports:** principal symbol; exact directions; constrained domain.

**Repair and price:** State the correct constrained/Hodge theorem and its domain, rather than claiming full ellipticity on unspecified L2 forms.

**Review:** action_section_pending_review.md, section 17.

## af_curl_selfadjoint

**Source:** 62:27-27.

The unmodified operator is essentially self-adjoint on every odd shell.

**Verdict:** adjoint_convention_incorrect_on_even_middle_degree. For even middle degree on S5/S9, unmodified star d is formally skew-adjoint under the standard conventions; a factor of i is needed for the self-adjoint version. The supplied positive-real mass interpretation is not automatic.

**Premises/imports:** degree parity; complexification; orientation; analytic domain.

**Repair and price:** Choose the correct adjoint convention and establish its spectrum and physical map; retain the distinction between the analytic theorem and bounded algebraic checks.

**Review:** action_section_pending_review.md, section 17.

**Bounded formal evidence:** GaugeFiveSphereObstructions.skew_inner_self_zero, GaugeFiveSphereObstructions.skew_real_eigenvalue_zero. Conditional inner-product algebra for a skew operator; does not formalize the Hodge integration-by-parts theorem or its analytic domain.

## af_contact_rank_middle

**Source:** 62:28-29.

The rank 2n of the contact distribution makes star d act on coexact n-forms.

**Verdict:** domain_requires_definition. Star d preserves form degree on dimension 2n+1 at degree n by degree arithmetic. The rank of a contact distribution does not by itself define the coexact analytic domain or identify it with horizontal forms.

**Premises/imports:** degree calculation; coexact subspace; bundle representation; Sobolev domain.

**Repair and price:** Define the operator and closed domain, prove invariance and distinguish the coexact condition from pointwise horizontality.

**Review:** action_section_pending_review.md, section 17.

## af_unified_repeat

**Source:** 62:30-31.

The unified so(2n+1) connection splits as spin plus internal connection.

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

## af_noncomm_torsion_repeat

**Source:** 62:32-34.

The noncommuting components produce torsion.

**Verdict:** nonzero_torsion_inference_fails. Nonzero Hopf curvature or fiber holonomy does not force tangent torsion. The round metric with its Levi-Civita connection has zero frame torsion despite nonzero Hopf c1.

**Premises/imports:** soldering form; tangent connection; Hopf curvature distinguished from torsion.

**Repair and price:** Choose a connection with the claimed torsion and calculate it. State the additional choice and prove any relationship to Hopf data.

**Review:** action_section_pending_review.md, section 6.

## af_torsion_definition_repeat

**Source:** 62:34-35.

The frame-valued torsion is de plus omega wedge e.

**Verdict:** valid_conditional. The displayed Cartan formula is the frame-valued torsion two-form for the stated coframe and connection.

**Premises/imports:** coframe or soldering form; connection on the same associated bundle.

**Repair and price:** Keep its coefficient type explicit and do not silently replace it by a scalar contact three-form.

**Review:** action_section_pending_review.md, section 6.

## af_fiber_torsion_repeat

**Source:** 62:36-36.

Fiber holonomy supplies a nontrivial contribution to that frame torsion.

**Verdict:** nonzero_torsion_inference_fails. Nonzero Hopf curvature or fiber holonomy does not force tangent torsion. The round metric with its Levi-Civita connection has zero frame torsion despite nonzero Hopf c1.

**Premises/imports:** soldering form; tangent connection; Hopf curvature distinguished from torsion.

**Repair and price:** Choose a connection with the claimed torsion and calculate it. State the additional choice and prove any relationship to Hopf data.

**Review:** action_section_pending_review.md, section 6.

## af_contact_torsion

**Source:** 62:36-38.

The scalar contact three-form T is alpha wedge d alpha.

**Verdict:** definition_does_not_identify_torsions. Alpha wedge d alpha is a scalar three-form. The frame torsion in the same action is an associated-vector-valued two-form; these definitions do not make them equal.

**Premises/imports:** form degrees; coefficient bundles; contraction map.

**Repair and price:** Retain both definitions with distinct notation and supply any proposed correspondence explicitly.

**Review:** action_section_pending_review.md, section 6.

## af_induced_fields

**Source:** 62:39-40.

Both vielbein and spin connection are induced by contact data, making the action a pure contact functional.

**Verdict:** variational_problem_ambiguous. The source alternates between independent fields and fields induced from contact data. Stationarity on an induced family does not imply stationarity under all independent variations; an action definition is not its Euler–Lagrange equation.

**Premises/imports:** independent variables; constraints or induced maps; admissible variations.

**Repair and price:** Specify the field domain and use the chain rule or constraints. Demonstrate the component equations under that choice.

**Review:** action_section_pending_review.md, section 8.

## af_action22

**Source:** 62:41-47.

Equation (22) repeats the three-term action as a pure torsion-contact functional.

**Verdict:** action_not_yet_well_defined. The three-term display needs a scalar top-form integrand and a specified variational domain. The contact prefactor in Term I and uncontracted internal value in Term III obstruct that reading as printed.

**Premises/imports:** form degrees; invariant scalar contractions; independent fields and boundary conditions.

**Repair and price:** Repair those types explicitly, then define the functional and rederive its equations. Repairs do not by themselves prove uniqueness or the Standard Model.

**Review:** action_section_pending_review.md, section 8.

## af_action22_degree

**Source:** 62:45-45.

The torsion norm has an additional contact one-form prefactor.

**Verdict:** wrong_form_degree. T^A wedge star T_A already has top degree m. Multiplication by the contact one-form gives degree m+1 if exterior multiplication is meant; otherwise the proposed scalar top-form product is undefined.

**Premises/imports:** alpha is the contact one-form; Hodge star on dimension m.

**Repair and price:** Use a separately named scalar coefficient or supply an explicit contraction. The source's prefactor explanation must also be corrected.

**Review:** action_section_pending_review.md, section 9.

## af_action22_pairing

**Source:** 62:45-45.

The curvature Hodge norm is the quadratic gauge term.

**Verdict:** central_and_relative_scales_missing. The Killing form vanishes on an Abelian factor. Positive invariant central pairings and independent simple-factor scales remain; compact-simple uniqueness cannot fix all reductive gauge normalizations.

**Premises/imports:** reductive Lie algebra; invariant symmetric pairing; chosen central and simple-factor scales.

**Repair and price:** Specify these data and a physical normalization. A zero Abelian Killing form cannot produce a nonzero Maxwell norm.

**Review:** action_section_pending_review.md, section 11.

**Bounded formal evidence:** GaugeActionFoundationChecks.abelian_killing_zero, GaugeActionFoundationChecks.central_pairing_invariant, GaugeActionFoundationChecks.central_pairing_positive, GaugeActionFoundationChecks.central_pairing_not_killing_multiple. Checks Mathlib’s actual Abelian Killing form and a positive invariant central pairing; it does not formalize the full reductive classification or derive measured couplings.

## af_action22_internal

**Source:** 62:45-45.

The contact-curvature term is treated as a scalar despite its internal Lie-algebra value.

**Verdict:** missing_scalar_contraction. For Lie-algebra-valued F the linear contact-curvature term remains Lie-algebra valued. An invariant linear functional annihilates brackets and vanishes on a bracket-spanned sector. No full matter interaction action follows.

**Premises/imports:** invariant linear functional or representation contraction; fields and their types.

**Repair and price:** Supply the scalar pairing and all matter fields. Changing to a quadratic curvature or matter pairing is a changed action, not a derivation of the printed one.

**Review:** action_section_pending_review.md, section 10.

**Bounded formal evidence:** GaugeActionFoundationChecks.invariant_linear_form_zero_of_bracket_span, GaugeActionFoundationChecks.matrix_commutator_trace_zero. The first theorem explicitly assumes that brackets span the Lie algebra; it does not prove the semisimple spanning theorem. The second checks finite real-matrix commutator trace. Bundle and action interpretation remain written.

## af_hopf_curvature

**Source:** 63:3-5.

In the standard normalization d alpha is twice the pullback of the Fubini–Study form.

**Verdict:** valid_conditional. For the standard Hopf normalization d alpha = 2 pi-star omega_FS, with pi-star the pullback map, not multiplication by the numerical constant pi.

**Premises/imports:** standard connection and Fubini–Study normalization; projection map.

**Repair and price:** Preserve the pullback notation in transcription and state normalization choices.

**Review:** action_section_pending_review.md, section 19.

## af_contact_curvature_coupling

**Source:** 63:5-7.

Term III couples gauge curvature to powers of the Hopf curvature.

**Verdict:** missing_scalar_contraction. For Lie-algebra-valued F the linear contact-curvature term remains Lie-algebra valued. An invariant linear functional annihilates brackets and vanishes on a bracket-spanned sector. No full matter interaction action follows.

**Premises/imports:** invariant linear functional or representation contraction; fields and their types.

**Repair and price:** Supply the scalar pairing and all matter fields. Changing to a quadratic curvature or matter pairing is a changed action, not a derivation of the printed one.

**Review:** action_section_pending_review.md, section 10.

**Bounded formal evidence:** GaugeActionFoundationChecks.invariant_linear_form_zero_of_bracket_span, GaugeActionFoundationChecks.matrix_commutator_trace_zero. The first theorem explicitly assumes that brackets span the Lie algebra; it does not prove the semisimple spanning theorem. The second checks finite real-matrix commutator trace. Bundle and action interpretation remain written.

## af_trivial_contact_zero

**Source:** 63:7-8.

A trivial circle bundle forces alpha wedge d alpha to vanish identically.

**Verdict:** identical_vanishing_claim_false. On the trivial circle bundle over T2, alpha = dtheta + sin(x)dy gives alpha wedge d alpha = cos(x)dtheta wedge dx wedge dy, which is nonzero at some points. It is not globally contact; it refutes the claimed identical vanishing only.

**Premises/imports:** trivial bundle; explicit connection; local nonzero curvature.

**Repair and price:** Distinguish local/nonidentical nonvanishing from global contact. State any global contact hypothesis needed; do not infer zero action terms from c1=0 alone.

**Review:** action_section_pending_review.md, section 19.

**Bounded formal evidence:** GaugeActionFoundationChecks.trivial_bundle_curvature_coefficient. Checks the derivative of sin at zero only. The trivial principal bundle and connection construction are written; the example is not globally contact.

## af_trivial_action_zero

**Source:** 63:8-9.

Trivial bundle topology forces both the torsion term and Term III to vanish.

**Verdict:** identical_vanishing_claim_false. On the trivial circle bundle over T2, alpha = dtheta + sin(x)dy gives alpha wedge d alpha = cos(x)dtheta wedge dx wedge dy, which is nonzero at some points. It is not globally contact; it refutes the claimed identical vanishing only.

**Premises/imports:** trivial bundle; explicit connection; local nonzero curvature.

**Repair and price:** Distinguish local/nonidentical nonvanishing from global contact. State any global contact hypothesis needed; do not infer zero action terms from c1=0 alone.

**Review:** action_section_pending_review.md, section 19.

**Bounded formal evidence:** GaugeActionFoundationChecks.trivial_bundle_curvature_coefficient. Checks the derivative of sin at zero only. The trivial principal bundle and connection construction are written; the example is not globally contact.

## af_hopf_existence

**Source:** 63:9-11.

Nontrivial Hopf topology is the existence condition for two of the three action terms.

**Verdict:** identical_vanishing_claim_false. On the trivial circle bundle over T2, alpha = dtheta + sin(x)dy gives alpha wedge d alpha = cos(x)dtheta wedge dx wedge dy, which is nonzero at some points. It is not globally contact; it refutes the claimed identical vanishing only.

**Premises/imports:** trivial bundle; explicit connection; local nonzero curvature.

**Repair and price:** Distinguish local/nonidentical nonvanishing from global contact. State any global contact hypothesis needed; do not infer zero action terms from c1=0 alone.

**Review:** action_section_pending_review.md, section 19.

**Bounded formal evidence:** GaugeActionFoundationChecks.trivial_bundle_curvature_coefficient. Checks the derivative of sin at zero only. The trivial principal bundle and connection construction are written; the example is not globally contact.

## af_all_symbols_induced

**Source:** 63:12-14.

Every action symbol is induced from the Hopf fibration, with none imported.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_table_alpha

**Source:** 63:17-17.

Table 4 derives the connection one-form from Theorem 15 and section 4.1.

**Verdict:** valid_with_type_distinctions. An equivariant complement defines a principal connection. Its principal connection form, horizontal tensorial forms and local base gauge potentials are distinct objects.

**Premises/imports:** principal bundle; equivariant horizontal complement.

**Repair and price:** Specify which object the phrase gauge potential denotes at each step; retain the principal form's vertical reproduction law.

**Review:** action_section_pending_review.md, section 2.

## af_table_curvature

**Source:** 63:18-18.

Table 4 derives the standard Hopf curvature from equation (23).

**Verdict:** valid_conditional. For the standard Hopf normalization d alpha = 2 pi-star omega_FS, with pi-star the pullback map, not multiplication by the numerical constant pi.

**Premises/imports:** standard connection and Fubini–Study normalization; projection map.

**Repair and price:** Preserve the pullback notation in transcription and state normalization choices.

**Review:** action_section_pending_review.md, section 19.

## af_table_horizontal

**Source:** 63:19-19.

Table 4 identifies the contact kernel, horizontal complement and orthogonal complement via Proposition 4.

**Verdict:** valid_with_explicit_choice. The round metric defines an invariant orthogonal connection whose horizontal distribution equals the standard contact kernel. This describes a chosen connection, not all possible connections.

**Premises/imports:** round invariant metric; orthogonal connection.

**Repair and price:** State the metric and orthogonality choice explicitly; avoid using the existence of that connection as its uniqueness proof.

**Review:** action_section_pending_review.md, section 2.

## af_table_reeb

**Source:** 63:20-20.

Table 4 identifies the unit fiber Reeb field and star d R-flat = 2 R-flat using Theorem 37(ii).

**Verdict:** valid_only_with_dimension_scope. The normalized S3 Reeb identity is valid with the round orientation and radius conventions. The table does not supply a same-degree one-form identity on every higher shell.

**Premises/imports:** S3; round normalized contact metric.

**Repair and price:** State the S3 scope and normalization; inspect the cited Theorem 37(ii) as a separate operator assertion.

**Review:** action_section_pending_review.md, section 20.

**Reference issue:** The source cites Theorem 37(ii); the table occurrence does not extend the degree-compatible S3 identity to all odd spheres.

## af_table_frames

**Source:** 63:21-21.

Table 4 obtains the coframe and spin connection solely from contact data.

**Verdict:** uniqueness_not_established. A contact distribution does not select a coframe. A metric gives a Levi-Civita connection, while coframes retain orthogonal gauge freedom and other metric connections have contorsion freedom.

**Premises/imports:** metric; frame gauge; torsion constraint.

**Repair and price:** Specify the connection class and gauge equivalence. Derive any remaining induced data rather than calling them unique without conditions.

**Review:** action_section_pending_review.md, section 6.

## af_table_torsion

**Source:** 63:22-22.

Table 4 says tangent torsion is nonzero because the contact form and Chern class are nonzero.

**Verdict:** nonzero_torsion_inference_fails. Nonzero Hopf curvature or fiber holonomy does not force tangent torsion. The round metric with its Levi-Civita connection has zero frame torsion despite nonzero Hopf c1.

**Premises/imports:** soldering form; tangent connection; Hopf curvature distinguished from torsion.

**Repair and price:** Choose a connection with the claimed torsion and calculate it. State the additional choice and prove any relationship to Hopf data.

**Review:** action_section_pending_review.md, section 6.

## af_table_curvature_unified

**Source:** 63:23-23.

Table 4 obtains unified curvature from the connection decomposition and equation (24).

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

## af_table_normalizations

**Source:** 63:24-24.

Table 4 says the shell normalizations are fixed by Killing forms.

**Verdict:** central_and_relative_scales_missing. The Killing form vanishes on an Abelian factor. Positive invariant central pairings and independent simple-factor scales remain; compact-simple uniqueness cannot fix all reductive gauge normalizations.

**Premises/imports:** reductive Lie algebra; invariant symmetric pairing; chosen central and simple-factor scales.

**Repair and price:** Specify these data and a physical normalization. A zero Abelian Killing form cannot produce a nonzero Maxwell norm.

**Review:** action_section_pending_review.md, section 11.

**Bounded formal evidence:** GaugeActionFoundationChecks.abelian_killing_zero, GaugeActionFoundationChecks.central_pairing_invariant, GaugeActionFoundationChecks.central_pairing_positive, GaugeActionFoundationChecks.central_pairing_not_killing_multiple. Checks Mathlib’s actual Abelian Killing form and a positive invariant central pairing; it does not formalize the full reductive classification or derive measured couplings.

## af_table_operator

**Source:** 63:25-25.

Table 4 says the equivariant operator on the horizontal sector is unique.

**Verdict:** uniqueness_not_established. Schur's lemma on a representation does not by itself classify all differential operators, their lower-order terms or domains. Even-degree curl also needs a factor of i for the asserted self-adjoint convention.

**Premises/imports:** operator domain; equivariance representation; derivative order; lower-order terms; adjoint convention.

**Repair and price:** Prove a classification with these restrictions. Distinguish uniqueness of a principal symbol from uniqueness of an operator.

**Review:** action_section_pending_review.md, section 17.

## af_table_winding

**Source:** 63:26-26.

Table 4 identifies the Fourier winding label with the Chern class.

**Verdict:** distinct_integer_roles_conflated. A fixed bundle's Chern class and the Fourier character label of a section are different data. Varying a mode label does not vary the Chern class of the same principal bundle.

**Premises/imports:** fixed bundle; associated character or tensor power; Fourier mode.

**Repair and price:** Give the precise associated-bundle construction and identify which integer varies.

**Review:** action_section_pending_review.md, section 20.

## af_table_caption

**Source:** 63:28-28.

Table 4 establishes the Hopf origin of every action symbol.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_gapless_chain

**Source:** 63:29-31.

The derivation from Hopf topology through the action to the particle spectrum has no gaps or choices.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_chain_hopf

**Source:** 63:32-34.

The complex Hopf bundle has first Chern class one.

**Verdict:** valid_conditional. The standard finite complex Hopf bundle has the stated integral class; its universal circle-bundle construction is legitimate. Physical interpretation does not follow from that class alone.

**Premises/imports:** standard complex Hopf bundle; Chern-class convention.

**Repair and price:** Retain the topology and state separately the chosen connection, metric and physical map.

**Review:** action_section_pending_review.md, section 1.

## af_chain_contact

**Source:** 63:33-34.

That integer forces contact for the connection, unaffected by deformation.

**Verdict:** inference_not_established. Nonzero Chern class fixes a cohomology class, not pointwise contact for every connection. Adding a pulled-back base one-form changes curvature without changing the class and can destroy pointwise contact.

**Premises/imports:** specified principal connection; nondegenerate curvature at every base point.

**Repair and price:** Choose and justify the canonical connection or impose nondegeneracy. Do not promote its contact property to a consequence of c1 alone.

**Review:** action_section_pending_review.md, section 19.

## af_chain_potential

**Source:** 63:35-36.

The contact distribution is the gauge potential.

**Verdict:** valid_with_explicit_choice. The round metric defines an invariant orthogonal connection whose horizontal distribution equals the standard contact kernel. This describes a chosen connection, not all possible connections.

**Premises/imports:** round invariant metric; orthogonal connection.

**Repair and price:** State the metric and orthogonality choice explicitly; avoid using the existence of that connection as its uniqueness proof.

**Review:** action_section_pending_review.md, section 2.

## af_chain_operator

**Source:** 63:36-39.

There is exactly one first-order elliptic self-adjoint equivariant operator on the coexact horizontal middle forms, by Schur's lemma.

**Verdict:** uniqueness_not_established. Schur's lemma on a representation does not by itself classify all differential operators, their lower-order terms or domains. Even-degree curl also needs a factor of i for the asserted self-adjoint convention.

**Premises/imports:** operator domain; equivariance representation; derivative order; lower-order terms; adjoint convention.

**Repair and price:** Prove a classification with these restrictions. Distinguish uniqueness of a principal symbol from uniqueness of an operator.

**Review:** action_section_pending_review.md, section 17.

## af_chain_torsion_unique

**Source:** 63:40-42.

SO(4) equivariance uniquely forces the torsion norm as the action.

**Verdict:** claimed_uniqueness_refuted_in_stated_class. The earlier action review supplies inequivalent positive invariant frame-torsion quadratics and a written global construction. Equivariance alone does not reduce that class to one norm.

**Premises/imports:** frame-valued torsion; invariant contraction class; derivative order.

**Repair and price:** Narrow and justify the admissible class or include the independent contractions and their coefficients.

**Review:** action_section_pending_review.md, section 12.

**Bounded formal evidence:** GaugeTorsionQuadraticObstruction.alternative_positive, GaugeTorsionQuadraticObstruction.alternative_frame_invariant, GaugeTorsionQuadraticObstruction.alternative_not_proportional. Finite real-matrix quadratic witness with frame invariance. The identification with geometric torsion and global realization are separate written arguments.

## af_chain_tegr

**Source:** 63:41-42.

That torsion norm is structurally identical to teleparallel Einstein gravity.

**Verdict:** gravitational_equivalence_not_established. Teleparallel Einstein gravity uses a specified combination of three torsion contractions and a boundary relation, not an arbitrary plain torsion norm. The source has not established the claimed action equivalence and variations.

**Premises/imports:** soldering form; connection constraints; signature; contractions; boundary terms.

**Repair and price:** Derive the correct combination and Euler–Lagrange equations, and separately determine Newton and cosmological constants.

**Review:** action_section_pending_review.md, section 13.

## af_chain_curvature_unique

**Source:** 63:42-43.

Killing-form uniqueness forces the only quadratic curvature action.

**Verdict:** central_and_relative_scales_missing. The Killing form vanishes on an Abelian factor. Positive invariant central pairings and independent simple-factor scales remain; compact-simple uniqueness cannot fix all reductive gauge normalizations.

**Premises/imports:** reductive Lie algebra; invariant symmetric pairing; chosen central and simple-factor scales.

**Repair and price:** Specify these data and a physical normalization. A zero Abelian Killing form cannot produce a nonzero Maxwell norm.

**Review:** action_section_pending_review.md, section 11.

**Bounded formal evidence:** GaugeActionFoundationChecks.abelian_killing_zero, GaugeActionFoundationChecks.central_pairing_invariant, GaugeActionFoundationChecks.central_pairing_positive, GaugeActionFoundationChecks.central_pairing_not_killing_multiple. Checks Mathlib’s actual Abelian Killing form and a positive invariant central pairing; it does not formalize the full reductive classification or derive measured couplings.

## af_chain_contact_degree

**Source:** 63:43-45.

The proposed contact-curvature expression has top degree 1 + 2 + 2(n−1).

**Verdict:** degree_arithmetic_valid_not_uniqueness. The stated exterior-degree arithmetic is valid under the specified dimension. Correct degree is necessary for integration but does not prove scalar type, uniqueness, nonvanishing or physical equivalence.

**Premises/imports:** specified dimension and form types; invariant scalar contraction when needed.

**Repair and price:** Retain the arithmetic with its n restrictions and prove the additional properties independently.

**Review:** action_section_pending_review.md, section 12.

## af_chain_contact_unique

**Source:** 63:43-45.

It is the unique possible contact-curvature coupling of that degree.

**Verdict:** classification_not_established. For n at least two, alpha wedge Tr(F wedge F) wedge (d alpha)^(n−2) has top degree and is quadratic in F. Calling it Term III does not equate it to the printed term linear in F. The allowed action class is not exhausted.

**Premises/imports:** allowed fields; polynomial and derivative orders; invariance; equivalence modulo exact terms.

**Repair and price:** Define and classify the admissible class. Prove exclusions or equalities; acknowledge any new restriction and new term.

**Review:** action_section_pending_review.md, section 12.

## af_chain_exhaustion

**Source:** 63:45-46.

Those three terms exhaust all actions; no fourth term is possible.

**Verdict:** classification_not_established. For n at least two, alpha wedge Tr(F wedge F) wedge (d alpha)^(n−2) has top degree and is quadratic in F. Calling it Term III does not equate it to the printed term linear in F. The allowed action class is not exhausted.

**Premises/imports:** allowed fields; polynomial and derivative orders; invariance; equivalence modulo exact terms.

**Repair and price:** Define and classify the admissible class. Prove exclusions or equalities; acknowledge any new restriction and new term.

**Review:** action_section_pending_review.md, section 12.

## af_chain_maxwell

**Source:** 64:3-5.

Variation of the Abelian component derives Maxwell's equations.

**Verdict:** valid_form_only_conditionally. A chosen invariant curvature norm gives Yang–Mills theory, and its normalized Abelian restriction gives Maxwell theory. That conditional identity does not prove the printed derivative-square display or the full claimed matter theory.

**Premises/imports:** specified invariant pairing and fields; correct full curvature contraction; normalization.

**Repair and price:** Retain the conventional conditional calculation; verify the actual component expansion and physical field assignment.

**Review:** action_section_pending_review.md, section 14.

## af_chain_weak

**Source:** 64:5-5.

Variation of the weak components derives SU(2) Yang–Mills equations.

**Verdict:** valid_form_only_conditionally. A chosen invariant curvature norm gives Yang–Mills theory, and its normalized Abelian restriction gives Maxwell theory. That conditional identity does not prove the printed derivative-square display or the full claimed matter theory.

**Premises/imports:** specified invariant pairing and fields; correct full curvature contraction; normalization.

**Repair and price:** Retain the conventional conditional calculation; verify the actual component expansion and physical field assignment.

**Review:** action_section_pending_review.md, section 14.

## af_chain_color

**Source:** 64:5-6.

Variation of color components derives SU(3) Yang–Mills equations.

**Verdict:** valid_form_only_conditionally. A chosen invariant curvature norm gives Yang–Mills theory, and its normalized Abelian restriction gives Maxwell theory. That conditional identity does not prove the printed derivative-square display or the full claimed matter theory.

**Premises/imports:** specified invariant pairing and fields; correct full curvature contraction; normalization.

**Repair and price:** Retain the conventional conditional calculation; verify the actual component expansion and physical field assignment.

**Review:** action_section_pending_review.md, section 14.

## af_chain_einstein_cartan

**Source:** 64:6-6.

Spin and coframe variations derive Einstein–Cartan gravity.

**Verdict:** gravitational_equivalence_not_established. Teleparallel Einstein gravity uses a specified combination of three torsion contractions and a boundary relation, not an arbitrary plain torsion norm. The source has not established the claimed action equivalence and variations.

**Premises/imports:** soldering form; connection constraints; signature; contractions; boundary terms.

**Repair and price:** Derive the correct combination and Euler–Lagrange equations, and separately determine Newton and cosmological constants.

**Review:** action_section_pending_review.md, section 13.

## af_chain_vector_mass

**Source:** 64:7-7.

The torsion perturbation and Kato–Rellich theory give W and Z masses.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_chain_vertices

**Source:** 64:7-8.

Clebsch–Gordan and Peter–Weyl supply all gauge–matter vertices.

**Verdict:** interaction_derivation_not_supplied. The displayed matter currents assume representations, spinors, flavor matrices and charges. Term III's uncontracted curvature and representation decomposition do not derive their coefficients.

**Premises/imports:** matter fields and representations; Clifford action; flavor and charge conventions.

**Repair and price:** Supply a scalar matter action and derive these currents and selection rules. Full coefficient comparison remains distinct from the type objection.

**Review:** action_section_pending_review.md, section 16.

## af_chain_higgs

**Source:** 64:8-9.

The lowest scalar Beltrami eigenmode is the Higgs.

**Verdict:** scalar_mode_map_missing. The stated S3 operator acts on coexact one-forms. A scalar resonance cannot be inserted as a zero-form eigenmode of that unchanged domain without a defined map.

**Premises/imports:** operator domain; scalar representation; mode-to-field map.

**Repair and price:** Supply the map and scalar kinetic action. A representation label alone does not make the domains identical.

**Review:** action_section_pending_review.md, section 16.

## af_chain_component_identity

**Source:** 64:9-11.

One variational equation yields every conventional Standard Model term with identical structure.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_wrong_eq_references

**Source:** 64:10-11.

The component Standard Model action is displayed in equations (6)–(11).

**Verdict:** wrong_equation_locators. The local component action is equations (16)–(21), whereas the source points to (6)–(11). The wrong locators do not themselves settle the mathematical equivalence.

**Premises/imports:** original equation numbering.

**Repair and price:** Correct the references while preserving the original in the transcription; assess equivalence separately.

**Review:** action_section_pending_review.md, section 21.

**Reference issue:** Printed equations (6)-(11) are not silently rewritten as the local component equations (16)-(21).

## af_chain_species

**Source:** 64:12-14.

Shell Beltrami modes derive the complete listed species assignment.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_three_generations

**Source:** 64:14-15.

The integrable-to-chaotic transition at k=4 forces exactly three generations.

**Verdict:** generation_bridge_not_established. An asserted integrability transition does not count physical fermion generations without an admissibility and representation map. The later knot/generation review identifies additional proof gaps.

**Premises/imports:** dynamical system; transition proof; admissible physical modes.

**Repair and price:** Prove the transition in the stated system and derive why it yields exactly three physical generations.

**Review:** action_section_pending_review.md, section 22.

## af_determinant_masses

**Source:** 64:15-17.

Individual mass eigenvalues are computed from the zeta-regularized determinant with zero modes removed.

**Verdict:** determinant_not_individual_spectrum. A determinant aggregates spectral data and does not uniquely recover individual eigenvalues. A determinant weight is also distinct from a physical excitation energy.

**Premises/imports:** operator spectrum; regularization; determinant-to-observable map.

**Repair and price:** Supply the missing spectral reconstruction or direct eigenvalue calculation; keep the later determinant asymptotics scoped to their actual result.

**Review:** action_section_pending_review.md, section 22.

## af_mass_no_parameters

**Source:** 64:17-18.

The predicted spectrum has zero free parameters.

**Verdict:** depends_on_unresolved_spectral_and_calibration_steps. The later mass and calibration reviews separate determinant calculations, scale choices, shell labels and measured masses. Invoking the universal formula does not close those bridges.

**Premises/imports:** correct spectrum and regularization; determinant-to-mass map; calibration inputs.

**Repair and price:** Resolve those steps against the later exact replays and state the remaining supplied inputs.

**Review:** action_section_pending_review.md, section 22.

## af_lepton_pdg

**Source:** 64:18-19.

Every charged lepton mass agrees with PDG within error.

**Verdict:** empirical_comparison_not_certified. The occurrence records an asserted experimental agreement or numerical scale. It is not certified by its repetition; the observable definition, source date, convention and uncertainty need a targeted comparison.

**Premises/imports:** specified observable; experimental source and date; units and uncertainty.

**Repair and price:** Use the existing numerical reviews where applicable and complete any remaining comparison. Do not treat an order-of-magnitude assertion as a measurement.

**Review:** action_section_pending_review.md, section 23.

## af_quark_pdg

**Source:** 64:19-19.

Every quark mass agrees with PDG within error.

**Verdict:** universal_agreement_claim_refuted. The existing exact check puts the printed bottom-mass value below the paper's own quoted comparison interval. That single counterexample defeats the claim that every quark lies within error.

**Premises/imports:** printed mass formula/value; paper's quoted interval.

**Repair and price:** Correct the computation or narrow the agreement claim. Reassess other species individually rather than declaring all of them wrong.

**Review:** action_section_pending_review.md, section 22.

**Bounded formal evidence:** GaugeFiveSphereObstructions.printed_bottom_below_reported_interval. Exact comparison to the paper’s quoted interval, not an independently updated PDG assessment of every quark.

## af_boson_pdg

**Source:** 64:20-20.

The W, Z and Higgs masses all agree with PDG within error.

**Verdict:** empirical_comparison_not_certified. The occurrence records an asserted experimental agreement or numerical scale. It is not certified by its repetition; the observable definition, source date, convention and uncertainty need a targeted comparison.

**Premises/imports:** specified observable; experimental source and date; units and uncertainty.

**Repair and price:** Use the existing numerical reviews where applicable and complete any remaining comparison. Do not treat an order-of-magnitude assertion as a measurement.

**Review:** action_section_pending_review.md, section 23.

## af_neutrino_pdg

**Source:** 64:20-21.

Both named neutrino mass-squared splittings agree with PDG within error.

**Verdict:** comparison_requires_index_and_formula_repairs. The later neutrino checks record a prefactor inconsistency, splitting-index identity and a rounded delta32 comparison. They do not by themselves certify or refute both differently named delta21 and delta31 claims here.

**Premises/imports:** mass formula; correct splitting indices; uncertainties and rounding.

**Repair and price:** Recompute the two explicitly named splittings consistently after repairing the formula, using the later exact checks with their actual index scope.

**Review:** action_section_pending_review.md, section 22.

## af_geometry_cause

**Source:** 64:22-23.

Every derivation step is a theorem, so Hopf geometry is the cause of the physics.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_figure8_every_arrow

**Source:** 64:24-25.

Every arrow in Figure 8 is a theorem, with no modeling choices.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_atomic_observer

**Source:** 64:26-27.

The observer's atomic composition determines effective spacetime dimension.

**Verdict:** observer_bridge_supplied. Atomic observers, shell assignments, projection of bound states and the interpretation of the fiber as time are additional physical premises, not consequences of the named inclusions alone.

**Premises/imports:** observer composition; projection of fields and composites; time and signature map.

**Repair and price:** Construct the effective spacetime and observables, including projection dynamics, instead of identifying dimension from the proposed labels.

**Review:** action_section_pending_review.md, section 23.

## af_electron_s3

**Source:** 64:27-27.

Electrons are S3 eigenmodes.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_nucleon_s3

**Source:** 64:27-28.

Color-singlet quark composites propagate as S3 objects.

**Verdict:** observer_bridge_supplied. Atomic observers, shell assignments, projection of bound states and the interpretation of the fiber as time are additional physical premises, not consequences of the named inclusions alone.

**Premises/imports:** observer composition; projection of fields and composites; time and signature map.

**Repair and price:** Construct the effective spacetime and observables, including projection dynamics, instead of identifying dimension from the proposed labels.

**Review:** action_section_pending_review.md, section 23.

## af_dimension_time

**Source:** 64:29-30.

Observer propagation on S3 and a Wick-rotated fiber produce physical 3+1 spacetime.

**Verdict:** observer_bridge_supplied. Atomic observers, shell assignments, projection of bound states and the interpretation of the fiber as time are additional physical premises, not consequences of the named inclusions alone.

**Premises/imports:** observer composition; projection of fields and composites; time and signature map.

**Repair and price:** Construct the effective spacetime and observables, including projection dynamics, instead of identifying dimension from the proposed labels.

**Review:** action_section_pending_review.md, section 23.

## af_shell_growth

**Source:** 64:31-31.

Beltrami eigenvalues grow with the shell index.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_det_suppression

**Source:** 64:31-32.

The sector determinant supplies quadratic exponential suppression exp(−zeta(3)n squared).

**Verdict:** determinant_not_individual_spectrum. A determinant aggregates spectral data and does not uniquely recover individual eigenvalues. A determinant weight is also distinct from a physical excitation energy.

**Premises/imports:** operator spectrum; regularization; determinant-to-observable map.

**Repair and price:** Supply the missing spectral reconstruction or direct eigenvalue calculation; keep the later determinant asymptotics scoped to their actual result.

**Review:** action_section_pending_review.md, section 22.

**Reference issue:** Lemma 6 resolves to p.109, not the rejected p.95/p.143 table-cell heading candidates.

## af_energy_cost

**Source:** 64:32-33.

That determinant suppression forces increasing excitation energy on higher shells.

**Verdict:** energy_interpretation_not_derived. A determinant suppression factor or shell label is not an excitation-energy threshold. Claims about color motion, flavor motion and everyday accessibility need a Hamiltonian and observable map.

**Premises/imports:** physical energy operator; excitation process; confinement/flavor interpretation.

**Repair and price:** Derive the energy cost and accessibility statement, including the role of ordinary neutrino and hadronic observables.

**Review:** action_section_pending_review.md, section 23.

## af_color_energy

**Source:** 64:33-34.

Motion in the S5 direction changes color and requires confinement-scale energy.

**Verdict:** energy_interpretation_not_derived. A determinant suppression factor or shell label is not an excitation-energy threshold. Claims about color motion, flavor motion and everyday accessibility need a Hamiltonian and observable map.

**Premises/imports:** physical energy operator; excitation process; confinement/flavor interpretation.

**Repair and price:** Derive the energy cost and accessibility statement, including the role of ordinary neutrino and hadronic observables.

**Review:** action_section_pending_review.md, section 23.

## af_flavor_direction

**Source:** 64:34-35.

Motion in the S9 direction changes neutrino flavor and is barely detectable.

**Verdict:** energy_interpretation_not_derived. A determinant suppression factor or shell label is not an excitation-energy threshold. Claims about color motion, flavor motion and everyday accessibility need a Hamiltonian and observable map.

**Premises/imports:** physical energy operator; excitation process; confinement/flavor interpretation.

**Repair and price:** Derive the energy cost and accessibility statement, including the role of ordinary neutrino and hadronic observables.

**Review:** action_section_pending_review.md, section 23.

## af_everyday_s3

**Source:** 64:35-36.

Only S3 modes are dynamically accessible at everyday energies.

**Verdict:** energy_interpretation_not_derived. A determinant suppression factor or shell label is not an excitation-energy threshold. Claims about color motion, flavor motion and everyday accessibility need a Hamiltonian and observable map.

**Premises/imports:** physical energy operator; excitation process; confinement/flavor interpretation.

**Repair and price:** Derive the energy cost and accessibility statement, including the role of ordinary neutrino and hadronic observables.

**Review:** action_section_pending_review.md, section 23.

## af_gminus2_residual

**Source:** 64:36-36.

The higher shells explain a muon magnetic anomaly of order 10^−9.

**Verdict:** empirical_comparison_not_certified. The occurrence records an asserted experimental agreement or numerical scale. It is not certified by its repetition; the observable definition, source date, convention and uncertainty need a targeted comparison.

**Premises/imports:** specified observable; experimental source and date; units and uncertainty.

**Repair and price:** Use the existing numerical reviews where applicable and complete any remaining comparison. Do not treat an order-of-magnitude assertion as a measurement.

**Review:** action_section_pending_review.md, section 23.

## af_phase_residual

**Source:** 64:37-37.

The higher shells give torsion phase wobble of order 10^−6 radians.

**Verdict:** empirical_comparison_not_certified. The occurrence records an asserted experimental agreement or numerical scale. It is not certified by its repetition; the observable definition, source date, convention and uncertainty need a targeted comparison.

**Premises/imports:** specified observable; experimental source and date; units and uncertainty.

**Repair and price:** Use the existing numerical reviews where applicable and complete any remaining comparison. Do not treat an order-of-magnitude assertion as a measurement.

**Review:** action_section_pending_review.md, section 23.

## af_neutrino_residual

**Source:** 64:37-37.

The higher shells give neutrino masses of order 10^−11 MeV.

**Verdict:** empirical_comparison_not_certified. The occurrence records an asserted experimental agreement or numerical scale. It is not certified by its repetition; the observable definition, source date, convention and uncertainty need a targeted comparison.

**Premises/imports:** specified observable; experimental source and date; units and uncertainty.

**Repair and price:** Use the existing numerical reviews where applicable and complete any remaining comparison. Do not treat an order-of-magnitude assertion as a measurement.

**Review:** action_section_pending_review.md, section 23.

## af_th28_setup

**Source:** 64:38-40.

Assume a Hopf shell, contact form, unified connection, frame torsion and its curvature.

**Verdict:** supplied_setup_requires_specification. The named bundle, contact form, connection, torsion and curvature are the theorem’s proposed input data. Listing them does not establish that they are all induced uniquely or determine independent variations.

**Premises/imports:** specified bundle and structure group; coframe and connection types; admissible field configurations.

**Repair and price:** Make the data and their relations precise before proving uniqueness of an action or its physical consequences.

**Review:** action_section_pending_review.md, section 8.

## af_th28_forcing

**Source:** 64:40-41.

The bundle geometry forces the displayed universal Lagrangian.

**Verdict:** overclaim_relative_to_evidence. The asserted chain includes unresolved or false bundle, operator, action and physical identifications. Source citations and repeated displays do not establish that every arrow is forced.

**Premises/imports:** all preceding local claims; correctly typed variational theory; physical identification.

**Repair and price:** Replace the blanket forcing claim with separate proved conditional steps, explicit assumptions and unresolved steps. Reconstruct only the conclusions those steps support.

**Review:** action_section_pending_review.md, section 21.

## af_th28_density

**Source:** 64:42-42.

The displayed three-term expression is a scalar top-form Lagrangian.

**Verdict:** action_not_yet_well_defined. The three-term display needs a scalar top-form integrand and a specified variational domain. The contact prefactor in Term I and uncontracted internal value in Term III obstruct that reading as printed.

**Premises/imports:** form degrees; invariant scalar contractions; independent fields and boundary conditions.

**Repair and price:** Repair those types explicitly, then define the functional and rederive its equations. Repairs do not by themselves prove uniqueness or the Standard Model.

**Review:** action_section_pending_review.md, section 8.

## af_th28_torsion

**Source:** 64:43-44.

The first term is the uniquely admissible torsion functional.

**Verdict:** claimed_uniqueness_refuted_in_stated_class. The earlier action review supplies inequivalent positive invariant frame-torsion quadratics and a written global construction. Equivariance alone does not reduce that class to one norm.

**Premises/imports:** frame-valued torsion; invariant contraction class; derivative order.

**Repair and price:** Narrow and justify the admissible class or include the independent contractions and their coefficients.

**Review:** action_section_pending_review.md, section 12.

**Bounded formal evidence:** GaugeTorsionQuadraticObstruction.alternative_positive, GaugeTorsionQuadraticObstruction.alternative_frame_invariant, GaugeTorsionQuadraticObstruction.alternative_not_proportional. Finite real-matrix quadratic witness with frame invariance. The identification with geometric torsion and global realization are separate written arguments.

## af_th28_curvature

**Source:** 64:44-44.

The second term is the unique gauge-invariant curvature quadratic.

**Verdict:** central_and_relative_scales_missing. The Killing form vanishes on an Abelian factor. Positive invariant central pairings and independent simple-factor scales remain; compact-simple uniqueness cannot fix all reductive gauge normalizations.

**Premises/imports:** reductive Lie algebra; invariant symmetric pairing; chosen central and simple-factor scales.

**Repair and price:** Specify these data and a physical normalization. A zero Abelian Killing form cannot produce a nonzero Maxwell norm.

**Review:** action_section_pending_review.md, section 11.

**Bounded formal evidence:** GaugeActionFoundationChecks.abelian_killing_zero, GaugeActionFoundationChecks.central_pairing_invariant, GaugeActionFoundationChecks.central_pairing_positive, GaugeActionFoundationChecks.central_pairing_not_killing_multiple. Checks Mathlib’s actual Abelian Killing form and a positive invariant central pairing; it does not formalize the full reductive classification or derive measured couplings.

## af_th28_contact_unique

**Source:** 64:44-45.

The third term is the unique contact-curvature term of the required degree.

**Verdict:** classification_not_established. For n at least two, alpha wedge Tr(F wedge F) wedge (d alpha)^(n−2) has top degree and is quadratic in F. Calling it Term III does not equate it to the printed term linear in F. The allowed action class is not exhausted.

**Premises/imports:** allowed fields; polynomial and derivative orders; invariance; equivalence modulo exact terms.

**Repair and price:** Define and classify the admissible class. Prove exclusions or equalities; acknowledge any new restriction and new term.

**Review:** action_section_pending_review.md, section 12.

## af_th28_degree

**Source:** 64:45-45.

The stated third-term degree sum equals 2n+1.

**Verdict:** degree_arithmetic_valid_not_uniqueness. The stated exterior-degree arithmetic is valid under the specified dimension. Correct degree is necessary for integration but does not prove scalar type, uniqueness, nonvanishing or physical equivalence.

**Premises/imports:** specified dimension and form types; invariant scalar contraction when needed.

**Repair and price:** Retain the arithmetic with its n restrictions and prove the additional properties independently.

**Review:** action_section_pending_review.md, section 12.

## af_th28_topform

**Source:** 64:46-46.

The whole proposed action is an integrable top-form on the compact oriented odd sphere.

**Verdict:** action_not_yet_well_defined. The three-term display needs a scalar top-form integrand and a specified variational domain. The contact prefactor in Term I and uncontracted internal value in Term III obstruct that reading as printed.

**Premises/imports:** form degrees; invariant scalar contractions; independent fields and boundary conditions.

**Repair and price:** Repair those types explicitly, then define the functional and rederive its equations. Repairs do not by themselves prove uniqueness or the Standard Model.

**Review:** action_section_pending_review.md, section 8.

## af_th28_exhaustion

**Source:** 64:47-48.

Proving uniqueness in the three named classes exhausts all possible action terms.

**Verdict:** classification_not_established. For n at least two, alpha wedge Tr(F wedge F) wedge (d alpha)^(n−2) has top degree and is quadratic in F. Calling it Term III does not equate it to the printed term linear in F. The allowed action class is not exhausted.

**Premises/imports:** allowed fields; polynomial and derivative orders; invariance; equivalence modulo exact terms.

**Repair and price:** Define and classify the admissible class. Prove exclusions or equalities; acknowledge any new restriction and new term.

**Review:** action_section_pending_review.md, section 12.

## af_proof_torsion_unique

**Source:** 65:3-5.

Theorem 29 makes the SO(4)-equivariant positive torsion quadratics one-dimensional.

**Verdict:** claimed_uniqueness_refuted_in_stated_class. The earlier action review supplies inequivalent positive invariant frame-torsion quadratics and a written global construction. Equivariance alone does not reduce that class to one norm.

**Premises/imports:** frame-valued torsion; invariant contraction class; derivative order.

**Repair and price:** Narrow and justify the admissible class or include the independent contractions and their coefficients.

**Review:** action_section_pending_review.md, section 12.

**Bounded formal evidence:** GaugeTorsionQuadraticObstruction.alternative_positive, GaugeTorsionQuadraticObstruction.alternative_frame_invariant, GaugeTorsionQuadraticObstruction.alternative_not_proportional. Finite real-matrix quadratic witness with frame invariance. The identification with geometric torsion and global realization are separate written arguments.

## af_proof_prefactor

**Source:** 65:6-8.

The contact one-form prefactor supplies the correct top degree to the torsion norm.

**Verdict:** wrong_form_degree. T^A wedge star T_A already has top degree m. Multiplication by the contact one-form gives degree m+1 if exterior multiplication is meant; otherwise the proposed scalar top-form product is undefined.

**Premises/imports:** alpha is the contact one-form; Hodge star on dimension m.

**Repair and price:** Use a separately named scalar coefficient or supply an explicit contraction. The source's prefactor explanation must also be corrected.

**Review:** action_section_pending_review.md, section 9.

## af_proof_absorb_scale

**Source:** 65:8-8.

The overall torsion coefficient can be absorbed into shell normalization.

**Verdict:** parameter_freedom_not_removed. Calling a coefficient a shell invariant or overlap does not calculate it or remove the choices of pairing, mode normalization, scale and physical matching.

**Premises/imports:** normalized modes; overlap definition; scale and units; matching convention.

**Repair and price:** Compute each coefficient with declared inputs and separate predictions from calibration and supplied normalizations.

**Review:** action_section_pending_review.md, section 22.

## af_proof_tegr

**Source:** 65:9-12.

The plain torsion Hodge norm is the teleparallel equivalent of the Einstein action.

**Verdict:** gravitational_equivalence_not_established. Teleparallel Einstein gravity uses a specified combination of three torsion contractions and a boundary relation, not an arbitrary plain torsion norm. The source has not established the claimed action equivalence and variations.

**Premises/imports:** soldering form; connection constraints; signature; contractions; boundary terms.

**Repair and price:** Derive the correct combination and Euler–Lagrange equations, and separately determine Newton and cosmological constants.

**Review:** action_section_pending_review.md, section 13.

## af_proof_rarita

**Source:** 65:12-14.

The same norm is the spin-3/2 Rarita–Schwinger kinetic action in first-order supergravity.

**Verdict:** supergravity_identification_not_established. A Rarita–Schwinger action needs spinor- and Grassmann-valued one-forms, conjugation, soldering and an antisymmetric derivative contraction. A plain frame-torsion norm does not provide them.

**Premises/imports:** spin-3/2 representation; statistics; soldering form; local symmetry.

**Repair and price:** Supply those variables and derive action equivalence. The primary comparator read is not a full verification of the manuscript's references 120 and 121.

**Review:** action_section_pending_review.md, section 13.

## af_proof_cartan

**Source:** 65:14-15.

Cartan structure equations select this natural torsion quadratic.

**Verdict:** claimed_uniqueness_refuted_in_stated_class. The earlier action review supplies inequivalent positive invariant frame-torsion quadratics and a written global construction. Equivariance alone does not reduce that class to one norm.

**Premises/imports:** frame-valued torsion; invariant contraction class; derivative order.

**Repair and price:** Narrow and justify the admissible class or include the independent contractions and their coefficients.

**Review:** action_section_pending_review.md, section 12.

**Bounded formal evidence:** GaugeTorsionQuadraticObstruction.alternative_positive, GaugeTorsionQuadraticObstruction.alternative_frame_invariant, GaugeTorsionQuadraticObstruction.alternative_not_proportional. Finite real-matrix quadratic witness with frame invariance. The identification with geometric torsion and global realization are separate written arguments.

## af_proof_converge

**Source:** 65:15-17.

All three literature interpretations coincide on the Hopf bundle and force Einstein dynamics.

**Verdict:** gravitational_equivalence_not_established. Teleparallel Einstein gravity uses a specified combination of three torsion contractions and a boundary relation, not an arbitrary plain torsion norm. The source has not established the claimed action equivalence and variations.

**Premises/imports:** soldering form; connection constraints; signature; contractions; boundary terms.

**Repair and price:** Derive the correct combination and Euler–Lagrange equations, and separately determine Newton and cosmological constants.

**Review:** action_section_pending_review.md, section 13.

## af_proof_c1_torsion

**Source:** 65:16-16.

Nonzero first Chern class forces the tangent torsion.

**Verdict:** nonzero_torsion_inference_fails. Nonzero Hopf curvature or fiber holonomy does not force tangent torsion. The round metric with its Levi-Civita connection has zero frame torsion despite nonzero Hopf c1.

**Premises/imports:** soldering form; tangent connection; Hopf curvature distinguished from torsion.

**Repair and price:** Choose a connection with the claimed torsion and calculate it. State the additional choice and prove any relationship to Hopf data.

**Review:** action_section_pending_review.md, section 6.

## af_proof_compact_forms

**Source:** 65:18-20.

Every invariant symmetric bilinear form on a compact Lie algebra is a sum of Killing forms on its simple ideals.

**Verdict:** central_and_relative_scales_missing. The Killing form vanishes on an Abelian factor. Positive invariant central pairings and independent simple-factor scales remain; compact-simple uniqueness cannot fix all reductive gauge normalizations.

**Premises/imports:** reductive Lie algebra; invariant symmetric pairing; chosen central and simple-factor scales.

**Repair and price:** Specify these data and a physical normalization. A zero Abelian Killing form cannot produce a nonzero Maxwell norm.

**Review:** action_section_pending_review.md, section 11.

**Bounded formal evidence:** GaugeActionFoundationChecks.abelian_killing_zero, GaugeActionFoundationChecks.central_pairing_invariant, GaugeActionFoundationChecks.central_pairing_positive, GaugeActionFoundationChecks.central_pairing_not_killing_multiple. Checks Mathlib’s actual Abelian Killing form and a positive invariant central pairing; it does not formalize the full reductive classification or derive measured couplings.

## af_proof_simple_form

**Source:** 65:20-21.

For a compact simple real ideal the invariant form is unique up to scale.

**Verdict:** valid_conditional. For a compact simple real Lie algebra, invariant symmetric bilinear forms form a one-dimensional family. The overall scale is still free; the statement does not include a reductive center.

**Premises/imports:** compact simple real algebra; symmetric adjoint-invariant form.

**Repair and price:** Retain the restricted theorem and separately specify scales and central pairings.

**Review:** action_section_pending_review.md, section 11.

## af_proof_hodge_degree

**Source:** 65:21-22.

Hodge star sends a two-form to a (2n−1)-form, so the paired curvature norm is a top-form.

**Verdict:** degree_arithmetic_valid_not_uniqueness. The stated exterior-degree arithmetic is valid under the specified dimension. Correct degree is necessary for integration but does not prove scalar type, uniqueness, nonvanishing or physical equivalence.

**Premises/imports:** specified dimension and form types; invariant scalar contraction when needed.

**Repair and price:** Retain the arithmetic with its n restrictions and prove the additional properties independently.

**Review:** action_section_pending_review.md, section 12.

## af_proof_ym_unique

**Source:** 65:23-24.

Killing-form uniqueness supplies the sole gauge-invariant curvature quadratic.

**Verdict:** central_and_relative_scales_missing. The Killing form vanishes on an Abelian factor. Positive invariant central pairings and independent simple-factor scales remain; compact-simple uniqueness cannot fix all reductive gauge normalizations.

**Premises/imports:** reductive Lie algebra; invariant symmetric pairing; chosen central and simple-factor scales.

**Repair and price:** Specify these data and a physical normalization. A zero Abelian Killing form cannot produce a nonzero Maxwell norm.

**Review:** action_section_pending_review.md, section 11.

**Bounded formal evidence:** GaugeActionFoundationChecks.abelian_killing_zero, GaugeActionFoundationChecks.central_pairing_invariant, GaugeActionFoundationChecks.central_pairing_positive, GaugeActionFoundationChecks.central_pairing_not_killing_multiple. Checks Mathlib’s actual Abelian Killing form and a positive invariant central pairing; it does not formalize the full reductive classification or derive measured couplings.

## af_proof_fourform_s3

**Source:** 65:25-25.

The four-form Tr(F wedge F) vanishes on a three-dimensional manifold.

**Verdict:** degree_arithmetic_valid_not_uniqueness. The stated exterior-degree arithmetic is valid under the specified dimension. Correct degree is necessary for integration but does not prove scalar type, uniqueness, nonvanishing or physical equivalence.

**Premises/imports:** specified dimension and form types; invariant scalar contraction when needed.

**Repair and price:** Retain the arithmetic with its n restrictions and prove the additional properties independently.

**Review:** action_section_pending_review.md, section 12.

## af_proof_higher_pairing

**Source:** 65:25-27.

Multiplication by alpha wedge (d alpha)^(n−2) gives that curvature quadratic top degree on higher shells.

**Verdict:** degree_arithmetic_valid_not_uniqueness. The stated exterior-degree arithmetic is valid under the specified dimension. Correct degree is necessary for integration but does not prove scalar type, uniqueness, nonvanishing or physical equivalence.

**Premises/imports:** specified dimension and form types; invariant scalar contraction when needed.

**Repair and price:** Retain the arithmetic with its n restrictions and prove the additional properties independently.

**Review:** action_section_pending_review.md, section 12.

## af_proof_candidate_absorbed

**Source:** 65:27-27.

That quadratic contact-curvature term is already the stated Term III.

**Verdict:** classification_not_established. For n at least two, alpha wedge Tr(F wedge F) wedge (d alpha)^(n−2) has top degree and is quadratic in F. Calling it Term III does not equate it to the printed term linear in F. The allowed action class is not exhausted.

**Premises/imports:** allowed fields; polynomial and derivative orders; invariance; equivalence modulo exact terms.

**Repair and price:** Define and classify the admissible class. Prove exclusions or equalities; acknowledge any new restriction and new term.

**Review:** action_section_pending_review.md, section 12.

## af_proof_u1

**Source:** 65:28-28.

The unified bundle has only U(1) as structure group.

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

## af_proof_line_chern

**Source:** 65:28-29.

Higher Chern classes of that line bundle vanish.

**Verdict:** valid_conditional. A complex rank-one bundle has no Chern classes above the first. This does not make every higher curvature polynomial zero or identify the line with a color bundle.

**Premises/imports:** complex line bundle; total Chern class convention.

**Repair and price:** Retain the rank-one fact while separating Chern characters, powers of c1 and non-Abelian characteristic classes.

**Review:** action_section_pending_review.md, section 18.

## af_proof_c1_axiom

**Source:** 65:29-30.

Nonzero first Chern class is supplied by the axioms and Theorem 6.

**Verdict:** valid_conditional. The standard finite complex Hopf bundle has the stated integral class; its universal circle-bundle construction is legitimate. Physical interpretation does not follow from that class alone.

**Premises/imports:** standard complex Hopf bundle; Chern-class convention.

**Repair and price:** Retain the topology and state separately the chosen connection, metric and physical map.

**Review:** action_section_pending_review.md, section 1.

## af_proof_no_instanton

**Source:** 65:30-30.

No independent instanton number exists for the physical gauge theory.

**Verdict:** strong_cp_inference_fails. For a line bundle c2=0 does not imply Tr(F wedge F)=0; the rank-one Chern-Weil cancellation includes the square of Tr F. A color bundle is separate, and a vanishing integral does not set its coefficient theta to zero.

**Premises/imports:** line versus color bundle; characteristic-form conventions; physical theta including mass phases.

**Repair and price:** Specify the color bundle and quantum CP parameter, then prove its vanishing. Retain only the valid rank-one Chern-class fact.

**Review:** action_section_pending_review.md, section 18.

## af_proof_topology_exhausted

**Source:** 65:30-32.

Bundle topology and Term III exhaust the topological curvature content and rule out another term.

**Verdict:** classification_not_established. For n at least two, alpha wedge Tr(F wedge F) wedge (d alpha)^(n−2) has top degree and is quadratic in F. Calling it Term III does not equate it to the printed term linear in F. The allowed action class is not exhausted.

**Premises/imports:** allowed fields; polynomial and derivative orders; invariance; equivalence modulo exact terms.

**Repair and price:** Define and classify the admissible class. Prove exclusions or equalities; acknowledge any new restriction and new term.

**Review:** action_section_pending_review.md, section 12.

## af_proof_ym_history

**Source:** 65:33-34.

The curvature norm is the familiar Yang–Mills action, extended to compact groups with a chosen invariant pairing.

**Verdict:** valid_form_only_conditionally. A chosen invariant curvature norm gives Yang–Mills theory, and its normalized Abelian restriction gives Maxwell theory. That conditional identity does not prove the printed derivative-square display or the full claimed matter theory.

**Premises/imports:** specified invariant pairing and fields; correct full curvature contraction; normalization.

**Repair and price:** Retain the conventional conditional calculation; verify the actual component expansion and physical field assignment.

**Review:** action_section_pending_review.md, section 14.

## af_proof_maxwell

**Source:** 65:35-36.

A suitably normalized Abelian curvature norm gives the Maxwell action.

**Verdict:** valid_form_only_conditionally. A chosen invariant curvature norm gives Yang–Mills theory, and its normalized Abelian restriction gives Maxwell theory. That conditional identity does not prove the printed derivative-square display or the full claimed matter theory.

**Premises/imports:** specified invariant pairing and fields; correct full curvature contraction; normalization.

**Repair and price:** Retain the conventional conditional calculation; verify the actual component expansion and physical field assignment.

**Review:** action_section_pending_review.md, section 14.

## af_proof_qed

**Source:** 65:35-36.

The Abelian Maxwell action is identified as the classical electromagnetic part of quantum electrodynamics.

**Verdict:** conventional_comparison_with_limit. With the usual normalizations, Maxwell theory supplies the classical electromagnetic action used in QED. This familiar comparison does not claim or prove a quantization of the proposed Hopf theory.

**Premises/imports:** conventional Maxwell/QED interpretation; chosen invariant pairing and normalization.

**Repair and price:** Retain the limited comparison and separate it from the source’s broader claim to derive QED.

**Review:** action_section_pending_review.md, section 21.

## af_proof_electroweak

**Source:** 65:36-37.

The algebra decomposition alone yields the full Glashow–Weinberg–Salam theory.

**Verdict:** derivation_not_established. The named physical theory needs fields, representations, symmetry breaking or a replacement, couplings and an observable interpretation in addition to the supplied algebra.

**Premises/imports:** physical field content; representations; action and observables.

**Repair and price:** Derive these items from stated premises or list them as supplied structure. A familiar notation is not that derivation.

**Review:** action_section_pending_review.md, section 21.

## af_proof_qcd

**Source:** 65:38-39.

The color sector is identified with the quark model and quantum chromodynamics, citing Gross–Wilczek and Politzer.

**Verdict:** quantum_theory_import_unpaid. A classical curvature functional does not establish quantum electrodynamics, quantum chromodynamics or their cited quantum properties. Matter, quantization, gauge treatment and the relevant calculation remain needed.

**Premises/imports:** matter representation; quantization and measure; interactions; physical observables.

**Repair and price:** State the limited classical result and supply the further quantum construction and calculations separately.

**Review:** action_section_pending_review.md, section 21.

## af_proof_mass_replacement

**Source:** 65:40-42.

Torsion eigenvalue shifts replace electroweak symmetry breaking.

**Verdict:** physical_bridge_not_established. A geometric eigenvalue or a shell assignment is not yet a physical mass. The source needs a correctly typed kinetic action, field representation, scale and observable map; those are not supplied by naming a mode.

**Premises/imports:** operator and units; physical fields; kinetic normalization; mass observable.

**Repair and price:** Construct the physical field theory and derive its poles or equivalent mass observable; price any supplied shell labels, scales and perturbations.

**Review:** action_section_pending_review.md, section 22.

## af_proof_kinetic_identical

**Source:** 65:42-43.

The displayed Yang–Mills kinetic structure is identical to the conventional one.

**Verdict:** missing_maxwell_cross_term. The displayed derivative square omits the cross contraction in −F squared/4. A symmetric nonzero derivative table gives F=0 while that square is nonzero. A gauge-fixed interpretation requires a stated gauge and compatible action.

**Premises/imports:** local derivative table; full curvature expansion; gauge and boundary conditions.

**Repair and price:** Restore the cross term or state and justify the gauge-fixed formulation, reconciling the later denial of gauge-fixing terms.

**Review:** action_section_pending_review.md, section 14.

**Bounded formal evidence:** GaugeActionFoundationChecks.derivative_square_not_maxwell. A two-by-two real derivative-table counterexample, not a formalization of the global gauge theory or all Lorentzian boundary terms. The compact pure-gauge example remains written.

## af_proof_shell_scales

**Source:** 65:44-45.

Each shell coefficient is fixed by the Killing-form convention.

**Verdict:** central_and_relative_scales_missing. The Killing form vanishes on an Abelian factor. Positive invariant central pairings and independent simple-factor scales remain; compact-simple uniqueness cannot fix all reductive gauge normalizations.

**Premises/imports:** reductive Lie algebra; invariant symmetric pairing; chosen central and simple-factor scales.

**Repair and price:** Specify these data and a physical normalization. A zero Abelian Killing form cannot produce a nonzero Maxwell norm.

**Review:** action_section_pending_review.md, section 11.

**Bounded formal evidence:** GaugeActionFoundationChecks.abelian_killing_zero, GaugeActionFoundationChecks.central_pairing_invariant, GaugeActionFoundationChecks.central_pairing_positive, GaugeActionFoundationChecks.central_pairing_not_killing_multiple. Checks Mathlib’s actual Abelian Killing form and a positive invariant central pairing; it does not formalize the full reductive classification or derive measured couplings.

## af_proof_no_free_coupling

**Source:** 65:45-47.

All measured interaction strengths are parameter-free geometric invariants, computed in Part III.

**Verdict:** parameter_freedom_not_removed. Calling a coefficient a shell invariant or overlap does not calculate it or remove the choices of pairing, mode normalization, scale and physical matching.

**Premises/imports:** normalized modes; overlap definition; scale and units; matching convention.

**Repair and price:** Compute each coefficient with declared inputs and separate predictions from calibration and supplied normalizations.

**Review:** action_section_pending_review.md, section 22.

## af_proof_energy_continuation

**Source:** 65:48-49.

The source claims that Yang–Mills is the unique gauge-invariant energy with second-order Euler–Lagrange equations; the sentence continues on p.66.

**Verdict:** false_without_quadratic_restriction. The written gauge-invariant energy integral of |F|^2+lambda|F|^4 (lambda>0) has second-order nonlinear Euler-Lagrange equations and is not a multiple of Yang-Mills. Lean checks the local density and actual flux derivative; the smooth gauge-bundle variation remains written. A theorem explicitly restricted to quadratic curvature is not refuted by this example.

**Premises/imports:** Fixed smooth Riemannian metric and positive invariant pairing; Smooth connection and allowed variations with vanishing boundary term; lambda>0; no hypothesis forbidding fourth degree in curvature.

**Repair and price:** Retract the unqualified uniqueness assertion or justify an explicit restriction to quadratic curvature and fixed invariant pairings. Derivative order alone cannot supply this restriction.

**Continuation review:** [action_interaction_review.md](action_interaction_review.md), section 4.

**Bounded formal evidence:** GaugeActionInteractionChecks.nonlinear_density_nonnegative, GaugeActionInteractionChecks.nonlinear_density_not_quadratic, GaugeActionInteractionChecks.nonlinear_density_derivative, GaugeActionInteractionChecks.nonlinear_flux_derivative, GaugeActionInteractionChecks.nonlinear_principal_coefficient_positive. See [receipt](action_interaction_lean_receipt.json).

## af_enhanced_higher_sectors

**Source:** 61:9-10.

The same action adds the SU(4) and SU(5) higher-shell gauge sectors.

**Verdict:** bundle_and_algebra_not_specified_consistently. The source alternates between a U(1) bundle and non-Abelian spin/internal factors. Low so(2n+1) shells cannot all carry twelve independent generators; nested subgroups need not be independent commuting factors.

**Premises/imports:** structure group; representation; embeddings; shell restriction maps.

**Repair and price:** Give one consistent bundle and algebra diagram, including the representations, quotient and restrictions.

**Review:** action_section_pending_review.md, section 7.

