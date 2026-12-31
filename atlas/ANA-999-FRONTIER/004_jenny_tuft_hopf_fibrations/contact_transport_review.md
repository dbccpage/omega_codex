# Contact, transport and connection selection

This review maps 263 substantive extracted fragments on PDF pages 50–55 to 44 provisional claims. Thirteen page headers, page numbers or standalone line counters are verified layout nonclaims. All six pages have been visually inspected. Mapping is not final atomic completeness. Pages 50–55 now have [restored source text](source_edition.md#restored-source-page-50), visually compared against the PDF; full-paper transcription remains unfinished.

The formal results cover the torsor-origin inference, the inverse-adjoint matrix witness, and now an explicit connection/metric family with checked coordinate derivatives. General differential-geometric bridges are stated explicitly where still unformalized. The author's page-55 terminology is preserved: horizontal potential motion and the vertical Reeb field are distinct.

<a id="connection-metric-calculation"></a>
## What a metric selects, and what it does not

Definition 8 on [PDF page 50](303EA34A-D120-11F1-8256-DEFD2578C994.pdf#page=50) first specifies an equivariant complement to the vertical tangent distribution. Its next sentence identifies that complement with the metric orthogonal complement whenever an invariant metric is present. These are different conditions. The sentence is valid if it announces an additional choice of the metric's orthogonal connection. It is false if it claims that every connection already satisfies that choice.

Here is a global example with the derivatives included. Take the projection
\[
\pi:\mathbb R^2\longrightarrow\mathbb R,\qquad \pi(x,y)=x,
\]
and let the additive group \(\mathbb R\) act by \(R_t(x,y)=(x,y+t)\). The action is smooth, free and transitive on every fibre. The global product coordinates give its trivial principal-bundle presentation. Its derivative is the identity; the derivative of the orbit map sends \(b\) to \((0,b)\), while \(d\pi(u,v)=u\). Thus the vertical tangent vectors are exactly \((0,b)\).

For each real number \(a\), supply the smooth constant connection form
\[
\omega_a(u,v)=v+au,\qquad H_a=\ker\omega_a=\{(u,-au):u\in\mathbb R\}.
\]
It reproduces vertical generators: \(\omega_a(0,b)=b\). Right translation preserves it because the derivative is the identity and the group is Abelian. Every tangent vector has the decomposition
\[
(u,v)=(0,v+au)+(u,-au).
\]
The first term is vertical, the second horizontal, and their intersection is zero. These facts verify a principal connection in this coordinate presentation. Different values of \(a\) give different horizontal complements, while the bundle, projection and vertical distribution stay fixed.

Now fix the ordinary Euclidean metric \(g_0\). It is invariant under every \(R_t\), but
\[
g_0\bigl((1,-a),(0,1)\bigr)=-a.
\]
For every nonzero \(a\), a horizontal vector therefore fails to be orthogonal to a vertical vector. In this family, all horizontal vectors are orthogonal to all vertical vectors under the fixed metric if and only if \(a=0\). Invariance alone does not impose that value.

There are two legitimate repairs. One may choose the distinguished connection \(H_0=V^{\perp_{g_0}}\). Alternatively, keep \(H_a\) and choose
\[
g_a\bigl((u,v),(r,s)\bigr)=ur+(v+au)(s+ar),
\qquad g_a=dx^2+(dy+a\,dx)^2.
\]
This is a smooth symmetric bilinear metric with
\[
g_a((u,v),(u,v))=u^2+(v+au)^2>0\quad\text{for }(u,v)\ne(0,0).
\]
It is invariant under the same action. Moreover,
\[
g_a\bigl((u,v),(0,b)\bigr)=(v+au)b,
\]
so orthogonality to every vertical vector is equivalent to \(\omega_a(u,v)=0\). The repair works, but it changes the metric: \(g_a((1,0),(0,1))=a\), so distinct parameters give distinct metrics. The price is a stated compatibility choice, not a new uniqueness theorem.

The [32 checked declarations](connection_metric_lean_receipt.json) cover the real-coordinate action and its smoothness, orbit and projection derivatives, connection reproduction and equivariance, complementary submodules, and the bilinear, positive definite, invariant adapted metrics. The formal source uses the usual finite-dimensional product coordinates for differentiation and defines the Riemannian pairing explicitly; it does not confuse that pairing with the default product norm. Identifying these checked coordinate conditions with a trivial principal bundle is the written bridge above. The module does not instantiate a general principal-bundle API or prove the full affine-space classification of connections.

This example addresses the unrestricted invariant-metric implication in Definition 8. It does not dispute the standard Hopf connection after a compatible round metric has been supplied, nor does it claim a classification of connections for compact structure groups. The later statement that the connection is additional data is retained and supported by the explicit nonuniqueness family.

All 44 assessments now have an [explicit assumption and repair ledger](contact_assumption_ledger.md). It distinguishes what the passage supplies from what its conclusion still requires.

## Claim assessments

### contact_vertical_isomorphism

PDF p. 50, extracted fragments 3–12.

**Claim:** The fundamental-vector map identifies the Lie algebra with each vertical tangent fiber.

**Assessment (conditional_standard_result):** Valid for a smooth principal bundle; freeness alone for a general action does not supply the principal-bundle hypotheses.

**Repair and price:** Retain the principal-bundle smooth local triviality assumptions and formalize the orbit differential.

Formal status: pending.

Supplied premises: Smooth principal G-bundle.

### contact_right_action_equivariance

PDF p. 50, extracted fragments 10–13.

**Claim:** For a right action, #_(pg)=(R_g)_* #_p Ad_(g^-1).

**Assessment (inverse_adjoint_error):** The right-action identity instead gives #_(pg)=(R_g)_* #_p Ad_g. On G=GL(2,R), p=I, g=diag(2,1), xi=E12, the left side is 2 E12, while the printed right side is (1/2) E12.

**Repair and price:** Replace Ad_(g^-1) by Ad_g in this formula, or state the equivalent formula (R_g)_* #_p=#_(pg) Ad_(g^-1). Audit downstream conventions.

Formal status: Three exact real-matrix statements checked in Lean; the curve-derivative bridge remains written.

Supplied premises: The paper defines #_p(xi) by p exp(t xi)..

Formal evidence: `lean4/GaugeRightActionEquivariance.lean`; `right_action_lean_receipt.json`.

### contact_connection_definition

PDF p. 50, extracted fragments 14–17; PDF p. 50, extracted fragments 23–26.

**Claim:** An equivariant complement to the vertical tangent distribution is equivalent to a principal connection form.

**Assessment (conditional_definition):** The complement and equivariance describe a principal connection under the stated smooth principal-bundle setting.

**Repair and price:** Keep this conditional dictionary distinct from a unique connection or an equation of motion.

Formal status: pending.

Supplied premises: Smoothness; Principal bundle.

### contact_metric_forces_all_connections

PDF p. 50, extracted fragments 18–22.

**Claim:** An invariant metric forces the chosen connection complement to equal the orthogonal complement.

**Assessment (false_as_universal_statement):** Complementarity and right equivariance do not force metric orthogonality. On P=R x R with R translating y, omega_a=dy+a dx has H_a=span(1,-a). The fixed Euclidean metric is invariant but pairs (1,-a) with the vertical vector (0,1) to -a. If Definition 8 instead restricts attention to the orthogonal connection by definition, that is an additional compatibility choice, not a consequence for arbitrary connections.

**Repair and price:** State explicitly that H is chosen to be the orthogonal connection of the supplied metric, or supply a metric adapted to the chosen H. The example g_a=dx^2+(dy+a dx)^2 makes H_a orthogonal and depends on a. This prices a metric/connection compatibility choice; it does not refute the standard compatible Hopf construction.

Formal status: 32 printed declarations checked in GaugeConnectionMetricChoices.lean establish the global real-coordinate action, derivatives, connection complements and adapted metrics. The general principal-bundle API and Hopf-specific geometry are not formalized by this module.

Supplied premises: Smooth principal G-bundle; A supplied fixed G-invariant positive definite metric.

Formal evidence: [source](../../../../lean4/GaugeConnectionMetricChoices.lean), [checked receipt](connection_metric_lean_receipt.json). See the [explicit calculation](#connection-metric-calculation).

### contact_faithful_admissible_frames

PDF p. 50, extracted fragments 27–36.

**Claim:** A faithful representation identifies principal points with admissible frames of the associated bundle.

**Assessment (conditional_standard_result):** The fiberwise linear isomorphism and faithful injectivity follow from the associated-bundle construction. An embedded reduction requires the appropriate Lie-subgroup topology, not bare set-theoretic faithfulness.

**Repair and price:** Specify a smooth representation and the intended topology of the admissible-frame reduction; compact G suffices for an embedded faithful image.

Formal status: pending.

Supplied premises: Faithful smooth representation; Associated-bundle equivalence.

### contact_parallel_frame

PDF p. 50, extracted fragments 37–44; PDF p. 51, extracted fragments 15–18; PDF p. 54, extracted fragments 26–27.

**Claim:** Associated frames are transported by horizontal lifts.

**Assessment (conditional_standard_result):** This is the induced parallel transport for a supplied connection; it does not choose that connection.

**Repair and price:** Retain the base curve, initial point, and connection as inputs; prove existence and uniqueness of the lift.

Formal status: pending.

Supplied premises: Smooth principal connection.

### contact_parallel_vector

PDF p. 51, extracted fragments 3–3; PDF p. 51, extracted fragments 19–20.

**Claim:** The transported vector is [gamma_tilde(t),v] with v constant.

**Assessment (conditional_standard_result):** This is the associated-bundle parallel transport definition.

**Repair and price:** Formalize independence of representatives and composition along paths.

Formal status: pending.

Supplied premises: Supplied horizontal lift.

### contact_covariant_derivative

PDF p. 51, extracted fragments 4–14; PDF p. 51, extracted fragments 21–22.

**Claim:** Differentiating section components in the lifted frame gives the induced covariant derivative.

**Assessment (conditional_standard_result):** The displayed formula is standard after fixing the bundle, connection and tangent curve. Extraction splits its evaluation notation.

**Repair and price:** Use the visually verified formula and prove curve/representative independence.

Formal status: pending.

### contact_frame_equals_horizontal

PDF p. 51, extracted fragments 23–27; PDF p. 52, extracted fragments 6–12; PDF p. 54, extracted fragments 32–34.

**Claim:** The frame bundle is constituted by the horizontal distribution and its potential lines.

**Assessment (object_conflation):** Frames are linear isomorphisms; horizontal tangent vectors are not frames. A unit frame of a Hermitian line is also more restrictive than an arbitrary complex frame. Connection-induced transport does not identify these objects.

**Repair and price:** Name the unit-frame reduction and the connection on it. Replace identity of bundles by the precise transport correspondence.

Formal status: pending.

### contact_holonomy_transport

PDF p. 51, extracted fragments 28–30; PDF p. 54, extracted fragments 28–31.

**Claim:** Holonomy and covariant differentiation are recovered from horizontal transport.

**Assessment (conditional_standard_result):** This requires a connection and initial principal frame; the group representative of holonomy changes by conjugation when that frame changes.

**Repair and price:** Keep frame dependence and distinguish path holonomy from a representation of ordinary pi_1.

Formal status: pending.

Supplied premises: Supplied connection; Based loops.

### contact_noneliminability

PDF p. 51, extracted fragments 31–41; PDF p. 52, extracted fragments 19–24; PDF p. 53, extracted fragments 33–37.

**Claim:** No horizontal distribution or frame bundle can be specified independently of the principal field bundle.

**Assessment (overextended_definition):** The definition of a principal connection references a principal bundle. This does not prohibit independently specified distributions or frame bundles of separately given vector bundles.

**Repair and price:** Restrict the conclusion to the chosen definition and specify any reconstruction claim separately.

Formal status: pending.

### contact_connection_additional_datum

PDF p. 51, extracted fragments 42–46; PDF p. 53, extracted fragments 38–40.

**Claim:** The vertical distribution follows from the projection; a connection is additional affine data.

**Assessment (conditional_standard_result):** The distinction is retained. In the checked trivial additive-R model, every a gives a smooth equivariant complement ker(dy+a dx), and different a give different complements for the same projection and vertical distribution. This is an explicit nonuniqueness family, not a proof of the full affine-space classification of connections.

**Repair and price:** Retain the connection as extra data or state an explicit selection rule. A supplied metric can select its orthogonal connection; choosing an adapted metric does not make the original choice disappear. Neither distribution alone is a dynamical law.

Formal status: GaugeConnectionMetricChoices.connection_complement and different_connections check nonuniqueness for a global coordinate model. The general affine-space theorem and physical dynamics remain outside this proof.

Supplied premises: A supplied smooth principal bundle and projection.

Formal evidence: [source](../../../../lean4/GaugeConnectionMetricChoices.lean), [checked receipt](connection_metric_lean_receipt.json). See the [explicit calculation](#connection-metric-calculation).

### contact_hopf_fibers

PDF p. 51, extracted fragments 47–49.

**Claim:** The standard Hopf circle fibers have vertical tangent spanned by ip.

**Assessment (conditional_standard_result):** Valid for the displayed standard circle action and unit round sphere.

**Repair and price:** Keep the specified action and geometry; formalize the derivative.

Formal status: pending.

### contact_minimal_quantum_phase

PDF p. 51, extracted fragments 50–51.

**Claim:** This Hopf bundle is the minimal compact quantum phase description.

**Assessment (physical_import_unproved):** The geometric construction does not establish a minimal physical model or its observables.

**Repair and price:** State the physical identification and minimality criterion as assumptions unless derived.

Formal status: pending.

### contact_standard_hopf_connection

PDF p. 52, extracted fragments 3–4; PDF p. 53, extracted fragments 45–47; PDF p. 54, extracted fragments 3–4; PDF p. 55, extracted fragments 40–41.

**Claim:** For the standard round Hopf geometry, the contact kernel is the orthogonal connection.

**Assessment (conditional_standard_result):** This construction uses the specified metric and standard contact form. It does not prove uniqueness from topology alone.

**Repair and price:** Retain those geometric data and separate the valid construction from its claimed inevitability.

Formal status: pending.

### contact_horizontal_beltrami

PDF p. 52, extracted fragments 4–5; PDF p. 54, extracted fragments 22–25; PDF p. 55, extracted fragments 43–44.

**Claim:** Horizontal lifts are Beltrami flow lines.

**Assessment (unproved_beyond_terminology):** Page 55 explicitly names horizontal motion 'Beltrami' while distinguishing it from the vertical Reeb field. That convention alone does not prove a curl eigenfield equation for arbitrary horizontal lifts or select a vector field.

**Repair and price:** Specify the vector field, metric, operator and eigenvalue; otherwise label this only as terminology. Do not claim that the author's terminology identifies horizontal and vertical curves.

Formal status: pending.

### contact_canonical_chain

PDF p. 52, extracted fragments 13–18.

**Claim:** The bundle forces the flow, unique action, and every subsequent resonance.

**Assessment (dependency_gap):** The claim relies on the disputed connection selection and action uniqueness, and on later Theorems 28,29,31 and Corollary 9.

**Repair and price:** Audit each implication separately and retain all added metric, action and spectral data.

Formal status: pending.

### contact_curvature_decomposition

PDF p. 52, extracted fragments 25–30.

**Claim:** F_(A1+A2)=F_A1+F_A2+[A1 wedge A2].

**Assessment (conditional_algebraic_identity):** Valid with a consistent Lie-algebra-valued wedge convention. It is an expansion of curvature, not a complete definition of interaction.

**Repair and price:** Specify the common Lie algebra and wedge normalization.

Formal status: pending.

### contact_commuting_global_product

PDF p. 52, extracted fragments 31–34.

**Claim:** Commuting sector Lie algebras imply a global direct-product structure group and trivial field.

**Assessment (false_global_inference):** Lie algebra splitting does not distinguish a direct-product group from a central quotient. Nor does a product group force a trivial principal bundle.

**Repair and price:** Separate Lie algebra, global group, and bundle topology; add connectedness/simply-connectedness hypotheses where needed.

Formal status: pending.

### contact_cross_curvature_universal

PDF p. 52, extracted fragments 35–39.

**Claim:** Nonzero cross-sector curvature is precisely the obstruction encoded by Hopf cohomology.

**Assessment (unsupported_identification):** A universal classifying ring does not determine a chosen Lie bracket or force physical coupling. Shared matter can couple commuting gauge sectors.

**Repair and price:** Specify the group, representation, bundle map and action; remove the claimed equivalence until proved.

Formal status: pending.

### contact_prequantization_convention

PDF p. 52, extracted fragments 40–46.

**Claim:** The displayed Kostant-Souriau commutator is equivalent to curvature i omega/hbar.

**Assessment (conditional_convention_resolved):** The printed i/hbar curvature is compatible with Q_f=-i hbar nabla_Xf+f and the positive commutator convention when i_Xf omega=df, {f,g}=omega(Xf,Xg), and curvature is [nabla_X,nabla_Y]-nabla_[X,Y]. The commutator defect is -hbar^2 times multiplication by F(Xf,Xg)-(i/hbar){f,g}. A full polynomial-domain realization checks this identity and its curvature-parameter equivalence. A flat connection in this fixed prequantum prescription fails the canonical pair relation; a topologically trivial bundle can nevertheless carry the required nonflat connection.

**Repair and price:** State all three sign conventions, nonzero hbar and the common smooth domain. Keep the valid conditional prequantization identity; separately supply polarization, the physical Hilbert domain and observables. Do not turn nonzero connection curvature into a proof of nontrivial bundle topology.

Formal status: 20 declarations in GaugePrequantizationChecks.lean check genuine partial-derivative operators on all complex polynomials in q,p. The general smooth-manifold identity is derived in the written review; Hilbert-domain analysis and global bundle existence are not formalized here.

Detailed calculation: [prequantization and the uncertainty chain](prequantization_review.md). Formal evidence: [source](../../../../lean4/GaugePrequantizationChecks.lean), [checked receipt](prequantization_lean_receipt.json).

### contact_transport_uncertainty

PDF p. 53, extracted fragments 3–7.

**Claim:** The four stated transport-momentum and curvature conditions are equivalent.

**Assessment (quantifier_and_domain_gap):** With F=(i/hbar)B and commuting fields, [P_X,P_Y]=-i hbar B(X,Y), so the printed hbar/2 Robertson coefficient is correct on a suitable common symmetric-operator domain. Strict positivity additionally needs a nonzero expectation in the chosen normalized state. A checked Hermitian two-by-two pair has nonzero commutator but zero commutator expectation and variances 0 and 1 in a normalized state. This witnesses the state-quantifier gap, not a finite-dimensional canonical commutation representation. The written review also gives a nonzero smooth curvature supported away from the state, for which every curvature expectation in that state vanishes.

**Repair and price:** Specify the measure, common domain, symmetry conditions on the transport operators and normalized state; say whether existence ranges over states. Separate nonzero curvature, state-dependent positive uncertainty, flatness, trivial holonomy and topological product structure.

Formal status: Five exact complex-matrix declarations check Hermiticity, normalization, nonzero commutator, zero expectation and variances. The smooth transport example and Robertson domain requirements are written; no general uncertainty theorem is claimed.

Detailed calculation: [prequantization and the uncertainty chain](prequantization_review.md). Formal evidence: [source](../../../../lean4/GaugePrequantizationChecks.lean), [checked receipt](prequantization_lean_receipt.json).

### contact_flat_global_frame

PDF p. 53, extracted fragments 5–7.

**Claim:** No covariantly constant global trivialization is equivalent to nonzero curvature.

**Assessment (false_without_holonomy_hypothesis):** On the symplectic cylinder S1 x R, the topologically trivial line bundle with connection d+i a dtheta is flat but has holonomy exp(-2 pi i a). For nonintegral a it has no nonzero global parallel frame. Conversely, the checked polynomial prequantum operators arise from a nonflat connection on a topologically trivial line bundle over R2. Flatness, trivial holonomy and product-bundle topology are different conditions. If the discussion is restricted to F=(i/hbar)omega throughout, that restriction must be stated rather than used to justify an equivalence for arbitrary connections.

**Repair and price:** Distinguish local curvature, global holonomy and underlying topology. Trivial holonomy supplies a parallel frame on a connected base; flatness alone needs additional global hypotheses. Specify the class of connections in the four-way chain.

Formal status: The cylinder holonomy calculation is written evidence, not formalized here. The polynomial operators of a nonflat connection on a trivial planar line bundle are checked in GaugePrequantizationChecks; the manifold/bundle interpretation is written.

Detailed calculation: [the repaired chain](prequantization_review.md#4-repair-the-chain-instead-of-merging-different-conditions).

### contact_compact_prequantum_chern

PDF p. 53, extracted fragments 8–10.

**Claim:** A compact prequantized symplectic manifold has nonzero first Chern class; unit S2 gives Hopf.

**Assessment (conditional_with_missing_boundary_assumption):** For a positive-dimensional closed symplectic manifold, exact omega would contradict its nonzero volume integral. Compactness with boundary alone does not suffice. The S2 bundle statement is conditional on integral area and normalization.

**Repair and price:** Require closedness, positive dimension, integral symplectic class and fixed sign/area conventions.

Formal status: pending.

### contact_uncertainty_equals_cross_coupling

PDF p. 53, extracted fragments 10–12.

**Claim:** Quantum noncommutativity and cross-gauge coupling are the same curvature obstruction.

**Assessment (unsupported_equivalence):** Abelian line curvature may be nonzero with no cross-sector Lie brackets. Global product topology and connection curvature are distinct.

**Repair and price:** Give explicit maps between the two problems and prove both directions, or remove the equivalence.

Formal status: pending.

### contact_figure8_every_arrow

PDF p. 53, extracted fragments 13–15.

**Claim:** Every arrow in the derivation chain is a theorem with no modeling choice.

**Assessment (overclaim):** The caption is a substantive claim. The reviewed chain already contains physical identifications, metric data, and invalid uniqueness arguments. This rendered page contains the caption without the diagram itself.

**Repair and price:** Locate and audit the actual diagram and every edge; mark supplied inputs and failed implications.

Formal status: pending.

### contact_field_bundle_dictionary

PDF p. 53, extracted fragments 17–28; PDF p. 55, extracted fragments 39–40.

**Claim:** Every physical field is identically a fiber bundle with section, as a theorem.

**Assessment (conditional_modeling_framework):** Once local smooth fields and compatible transition laws are assumed, a bundle formalism is available. Those assumptions and the chosen symmetry action are not derived from the statement that physics is consistent.

**Repair and price:** State the field model, regularity, transition maps and representation as supplied data.

Formal status: pending.

### contact_connection_local_dictionary

PDF p. 53, extracted fragments 29–32; PDF p. 55, extracted fragments 14–17.

**Claim:** A local gauge potential represents a connection used to differentiate associated fields.

**Assessment (conditional_standard_result):** The local expression depends on a trivialization and a given connection. The dictionary does not select a connection.

**Repair and price:** State transformation conventions and avoid inferring uniqueness from this representation.

Formal status: pending.

### contact_chern_forces_contact

PDF p. 53, extracted fragments 41–44; PDF p. 55, extracted fragments 13–13; PDF p. 55, extracted fragments 18–24.

**Claim:** A nonzero first Chern class forces a contact connection and uniquely determines its kernel.

**Assessment (false_as_topological_uniqueness):** The Chern class fixes a curvature cohomology class, not its pointwise rank or a unique connection. A connection can be modified by a basic one-form without changing that class.

**Repair and price:** Supply the round metric and any invariance/normalization requirement, and prove uniqueness within that restricted class.

Formal status: pending.

### contact_hopf_normalization

PDF p. 54, extracted fragments 5–9.

**Claim:** The displayed curvature and Chern formulas fix a flux of 2 pi.

**Assessment (normalization_audit_required):** The pullback coefficient and the normalization of omega_FS must be made compatible. Curvature on the total bundle is basic; an integral over CP1 means its descended base form.

**Repair and price:** Define omega_FS and the descended curvature explicitly; verify the factors rather than conflating pi the map with pi the number.

Formal status: pending.

### contact_trivial_contact_counterexample

PDF p. 54, extracted fragments 9–11.

**Claim:** A trivial circle bundle has no contact connection and no gauge potential.

**Assessment (written_counterexample):** On R2 times S1, alpha=dtheta+x dy is an invariant principal connection with alpha wedge d alpha=dtheta wedge dx wedge dy nonzero. Here dtheta denotes the global angular Maurer-Cartan form.

**Repair and price:** Distinguish trivial bundles from flat product connections. Formalize this differential-form counterexample.

Formal status: pending.

### contact_hodge_degree

PDF p. 54, extracted fragments 12–15.

**Claim:** The Hodge dual of a torsion 2-form on S^(2n+1) is an n-form.

**Assessment (degree_error_for_n_greater_than_one):** The degree is 2n-1; equality with n requires n=1.

**Repair and price:** Restrict to S3 or define a different map. Rebuild higher-shell operator and spectral identifications.

Formal status: pending.

### contact_coexact_horizontal

PDF p. 54, extracted fragments 15–17; PDF p. 55, extracted fragments 41–43.

**Claim:** delta A=0 means coexact and forces the form to have no vertical component.

**Assessment (false_horizontal_inference):** delta A=0 is coclosedness. In relevant sphere degrees, Hodge theory can bridge to coexactness, but not to horizontality. The standard Hopf contact form on S3 is a curl eigenform and coexact while alpha(R)=1.

**Repair and price:** Supply the Hodge hypotheses and impose horizontality independently. Check whether the proposed operator preserves that restriction.

Formal status: pending.

### contact_potential_operator_type

PDF p. 54, extracted fragments 18–21.

**Claim:** The middle-degree Beltrami eigenproblem is the spectral equation of a principal connection 1-form.

**Assessment (type_and_structure_gap):** For n>1, an n-form is not a connection 1-form. Even in dimension three a horizontal scalar 1-form does not satisfy the normalization of a principal connection form on vertical generators.

**Repair and price:** Provide an explicit field conversion with its equivariance and normalization, or separate the two variables.

Formal status: pending.

### contact_reeb_definition

PDF p. 54, extracted fragments 35–37.

**Claim:** The standard Hopf contact form has its normalized vertical Reeb field.

**Assessment (conditional_standard_result):** The normalization alpha(R)=1 and contraction of d alpha determine the Reeb field. Tangency to the given Hopf fibers uses this particular standard contact form.

**Repair and price:** Retain the specific contact form and show the claimed vertical identification.

Formal status: pending.

### contact_higher_reeb_curl

PDF p. 54, extracted fragments 38–39; PDF p. 55, extracted fragments 45–46.

**Claim:** star d R-flat = 2n R-flat on every odd round sphere.

**Assessment (degree_error_for_n_greater_than_one):** The left side has degree 2n-1 and the right degree one. The familiar S3 identity does not extend in this displayed linear form.

**Repair and price:** Restrict to S3 or define a higher-dimensional curl with correctly matched degrees; recompute its spectrum.

Formal status: pending.

### contact_reeb_beltrami_import

PDF p. 54, extracted fragments 40–41; PDF p. 55, extracted fragments 46–46.

**Claim:** Etnyre-Ghrist identifies nonsingular rotational Beltrami fields and rescaled Reeb fields.

**Assessment (conditional_primary_source_checked):** Theorem 2.1 is stated for three-manifolds; its converse chooses an adapted metric. The authors discuss higher-dimensional extensions, which do not license the ill-typed displayed star-d-on-one-forms formula.

**Repair and price:** Retain the metric quantifier, nonsingularity and dimension-specific operator. Prove the particular fixed-round-metric claim separately.

Formal status: pending.

Primary source: [Etnyre and Ghrist, Contact Topology and Hydrodynamics I](https://etnyre.math.gatech.edu/preprints/papers/hydro.pdf), Theorem 2.1, PDF p. 7, and extension remark on p. 8. The converse selects an adapted metric. The stated theorem uses three-manifolds; its extension remark does not supply the manuscript's particular higher-dimensional linear operator.

### contact_beltrami_lineage

PDF p. 54, extracted fragments 42–48.

**Claim:** The cited force-free, helicity, knot and electromagnetic constructions establish the claimed identification.

**Assessment (citations_not_fully_audited):** These are distinct external results with their own hypotheses; historical breadth does not establish the paper's specific horizontal-flow construction.

**Repair and price:** Check the cited primary statements individually and map only their actual conclusions.

Formal status: pending.

### contact_terminological_convention

PDF p. 55, extracted fragments 3–7.

**Claim:** The paper names fibers field lines and horizontal motion potential or Beltrami flow.

**Assessment (supplied_terminology):** This explicitly distinguishes the Reeb field from horizontal motion. The terminology supplies no eigenvector equation for the latter.

**Repair and price:** Preserve the distinction and avoid using the name as a proof of a mathematical Beltrami property.

Formal status: pending.

### contact_operator_uniqueness

PDF p. 55, extracted fragments 8–12; PDF p. 55, extracted fragments 46–47.

**Claim:** Schur's lemma makes star d the only first-order equivariant self-adjoint elliptic operator.

**Assessment (missing_operator_restrictions):** Even on S3, adding a real scalar multiple of the identity preserves first-order principal symbol, equivariance and self-adjointness. Schur's lemma for fiber maps alone does not classify first-order differential operators.

**Repair and price:** State whether zero-order terms, scalar rescalings, parity and other natural operators are excluded; classify symbols and lower-order terms.

Formal status: pending.

### contact_curl_parity

PDF p. 55, extracted fragments 9–12.

**Claim:** Real star d is self-adjoint on middle-degree forms in every odd dimension.

**Assessment (adjoint_sign_error):** In dimension 4k+1, star d is formally skew-adjoint. The standard self-adjoint definition introduces i and complexifies the forms; S5 and S9 are affected.

**Repair and price:** Specify the dimension-dependent factor and complex domain, then recompute spectra, determinants and real-field interpretations.

Formal status: pending.

Primary source: [Christian Baer, The curl operator on odd-dimensional manifolds](https://arxiv.org/pdf/1702.02044), Lemma 2.1 and Definition 2.2, PDF p. 4. Star d is formally skew-adjoint in dimension 4k+1; the self-adjoint definition uses i star d there.

### contact_heap_origin

PDF p. 55, extracted fragments 25–34; PDF p. 55, extracted fragments 47–48.

**Claim:** The heap/torsor isomorphism class intrinsically selects an identity point.

**Assessment (lean_checked_algebraic_obstruction):** Translations preserve the additive torsor heap operation and every nonzero translation moves every point. A nontrivial torsor therefore has no point invariant under all translations.

**Repair and price:** Choose an origin or add a symmetry-breaking datum. A distinguished metric connection can be a separate geometric construction, not a consequence of the heap alone.

Formal status: Four Lean declarations checked; no classification of the actual connection torsor is claimed.

Supplied premises: Nontrivial additive commutative torsor.

Formal evidence: `lean4/GaugeTorsorOriginObstruction.lean`; `torsor_origin_lean_receipt.json`.

### contact_chosen_identity

PDF p. 55, extracted fragments 28–32.

**Claim:** After choosing e, the derived binary operation has identity e.

**Assessment (conditional_algebraic_result):** The identity laws are valid; their dependence on the chosen e is precisely what the subsequent inference loses.

**Repair and price:** Keep the choice explicit. Full heap/group equivalence can be imported separately.

Formal status: Two identity laws checked in the torsor Lean module; full group-structure construction not formalized here.

Supplied premises: Chosen point e.

Formal evidence: `lean4/GaugeTorsorOriginObstruction.lean`; `torsor_origin_lean_receipt.json`.

### contact_metric_can_distinguish

PDF p. 55, extracted fragments 35–38; PDF p. 55, extracted fragments 48–48.

**Claim:** The round metric and standard Hopf geometry distinguish the orthogonal contact connection.

**Assessment (conditional_after_extra_data):** This can supply a distinguished connection using additional geometry. It does not make the entire connection set a pointed torsor intrinsically, nor derive the metric from c1.

**Repair and price:** Name the extra metric and normalization and prove the appropriate uniqueness statement.

Formal status: pending.

## Transcription and scope

The rendered PDF confirms i/hbar in the prequantization curvature and hbar/2 in the uncertainty bound. The raw extraction lost fraction bars. These are extraction corrections, not defects in the source. See `transcription_corrections.json`.

A sourced result is not automatically a Lean result. The Etnyre–Ghrist metric quantifier and the dimension-dependent adjoint sign in Baer's curl definition are checked primary-source imports. Their full analytic theorems are not formalized here.

## Targeted citation support

The [citation audit](contact_citation_support.json) separates publication identity, the result actually inspected, and its application to this manuscript. It records the correction to reference 94 and the qualified reuse of reference 73 already stated above.

Wang’s [Theorem 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7AC585E9DDCEF66E15F24C3481EEF592/S0027763000023461a.pdf/on_invariant_connections_over_a_principal_fibre_bundle.pdf#page=8) classifies invariant connections for supplied symmetry data. Our inference is that the manuscript must still show that the allowed class contains exactly one connection. This preserves the legitimate orthogonal-connection construction after supplying a metric; it does not establish selection by the Chern class alone.
