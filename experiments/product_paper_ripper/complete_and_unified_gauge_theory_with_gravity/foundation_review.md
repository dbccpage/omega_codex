# Foundational claims: review in progress

Status: automated draft, awaiting human review. This is a partial audit, not a verdict on all 247 pages. The paper is the supplied August 14, 2026 manuscript by Jennifer Lorraine Nielsen, SHA-256 `73456d1aac8e8d10b5e02e3981ed69017d5f8ddb4c24526a2a75f5e58e8ac2a3`.

All 720 extracted fragments on PDF pp.13–29 have now been read, and all seventeen pages visually inspected. Figure 3 has an additional higher-resolution inspection and separate visual transcription. The final rows of Table 2 on p.18 overlap the footer; this is a source layout defect. The initial source mapping now covers all 720 fragments through 335 provisional assessments; final atomic completeness remains open. The prior version of this review is preserved in foundation_reading_receipt.json.

The new GaugeFoundationChecks module has twenty kernel-checked declarations. These establish the stated bundle, matrix, homotopy and derivative facts; they do not formalize principal-connection curvature or the paper's physical identifications. Existing charge-descent, phase-information and conditional-classification modules are reused. No new Rust implementation is needed for these checks.

The distinctions used here follow the supplied example: what the paper calculates, what it assumes, and what it claims. An assumption is not an error merely because it is supplied. An inference is defective when its stated premises do not establish its conclusion. The cost of a repair is the additional structure, restriction, theorem, or empirical input it needs.

## 1. The field-to-bundle construction needs gluing data

**Location:** Definition 1 and Theorem 1, PDF pp. 13–15, printed lines 267–313.

The data list gives a smooth manifold of values at each point and calls the selected assignment smooth. It does not specify the topology or smooth structure on the disjoint union relative to which that assignment is smooth. In the proof, smoothly varying local identifications and transition maps valued in the selected group are introduced by an appeal to local physical description. Those are additional compatibility data, not consequences of the fibers being individually diffeomorphic.

**Repair and price:** supply a compatible local trivialization atlas (or transition cocycle with its smoothness and gluing hypotheses), construct the bundle, then define smooth sections. This gives a conditional reconstruction theorem. It does not derive a gauge group or bundle topology from the bare concept of a field. Mathlib's `FiberBundleCore` already provides the appropriate construction interface; do not duplicate it. Formalization pending.

## 2. A nontrivial structure group does not make a bundle nontrivial

**Location:** Remark 1, PDF p. 15, printed lines 314–321.

The claimed implication fails for the product principal bundle `M × U(1) → M`. The group acts freely on the second coordinate and is nontrivial; the bundle has the global section `x ↦ (x,1)` and is trivial by construction. Group nontriviality, nonzero curvature, nontrivial holonomy, and nontrivial bundle topology are four distinct properties.

**Repair and price:** replace the implication with an explicit topological obstruction, such as an appropriate nonzero characteristic class. Such an obstruction must be established for the particular bundle. GaugeFoundationChecks now verifies a global chart and continuous global section of Mathlib's trivial circle bundle, with a nontrivial circle group. Its generic unique-translation theorem verifies the free/transitive fiber action algebra. The smooth principal-bundle interpretation is a written bridge, not a new formal classification theorem.

## 3. The derivative formula uses more than an arbitrary smooth fiber

**Location:** Theorem 2, PDF pp. 15–16, printed lines 330–346.

Definition 1 allows any smooth manifold as fiber. The displayed difference of two fiber values and division by a real parameter are not defined on a general manifold. A horizontal distribution can define a vertical component of the derivative of a section, but that is not the displayed subtraction formula. The local expression `∂ + A` acting linearly on field values additionally needs a representation and a vector bundle.

**Repair and price:** either restrict the statement to vector bundles with linear connections, or write the general Ehresmann-connection derivative as a vertical tangent vector. Distinguish a connection on the whole bundle from knowledge of the derivative of one selected section. For the scalar local operators D_c f = f′ + cf, the new module proves additivity, the Leibniz rule, agreement on the zero section, and distinction on the constant-one section when c differs. This refutes recovery from one selected section; it does not refute the standard correspondence with a full covariant-derivative operator. A general connection supplies a complement to the vertical tangent distribution; writing it as an orthogonal complement additionally supplies a metric.

## 4. Lie algebra coupling does not imply a topologically nontrivial bundle

**Location:** Theorem 5, PDF pp. 20–21, and Theorem 9, p. 25.

The curvature expansion is a legitimate algebraic calculation under the stated local conventions. The inference from its nonzero cross bracket to topological nontriviality is not.

A concrete test uses the two-dimensional real affine Lie algebra. Let `X = diag(1,0)` and `Y = E₁₂`; then `[X,Y] = Y ≠ 0`. Their one-dimensional spans are Lie subalgebras and their vector-space sum is direct. On the **trivial** principal affine-group bundle over `R²`, take the global potential `A = X dx + Y dy`. Its curvature is `Y dx ∧ dy`, with a nonzero cross-sector term. The global product bundle remains trivial. This directly tests the implication in Theorem 9, without requiring a compact-group assumption absent from that theorem's antecedent.

**Repair and price:** retain the local curvature decomposition, state the dimension and connection-extension hypotheses, and remove the equivalence with bundle triviality. A separate topological premise is needed for any topological conclusion. GaugeFoundationChecks now uses Mathlib matrices and its associative Lie bracket: it constructs the actual affine Lie subalgebra, decomposes each member into the two spans, proves those spans disjoint and each sector commutative, and proves [X,Y] = Y ≠ 0. It does not identify all of gl(2) with these two lines. The global-potential curvature calculation remains the written bridge above. Existing Rust matrix/Lie operations were inspected and not duplicated; no Rust replay is asserted.

## 5. Vanishing cross brackets are not absence of all interaction

**Location:** Corollary 2 and the surrounding argument, PDF p. 21; Remark 13, p. 28.

The zero cross brackets of a direct-product Lie algebra establish a split curvature expression. They do not exclude a matter field charged under both factors. For example, the supplied representation and kinetic term `|dφ + i(q₁A₁ + q₂A₂)φ|²` couple a scalar to both Abelian potentials even though the two Lie algebras commute. This is an alternative dynamical model, not a claim that the manuscript has supplied that matter sector.

**Repair and price:** restrict the result to the particular cross-curvature term, or explicitly exclude all shared matter representations and other gauge-invariant couplings. The exclusion is additional physical structure. Formalization pending.

There is a further wording issue in Corollary 2: an actual Lie-group embedding of a direct product preserves commutation of its factor subgroups. An enlarged theory can recover some Standard Model content through a different decomposition or representation, but merely embedding the existing product does not make its commuting factors fail to commute. Specify what is recovered and which new sector identifications replace the original ones.

## 6. Definition 2 has a representative-dependent charge test

**Location:** PDF p. 22, printed lines 493–505; visually confirmed against the PDF.

The formula permits real `q` and specifies each holonomy angle only modulo `2π`. The same identity element has representatives `0` and `2π`. At `q = 1/2`, the proposed identity test yields `exp(iq·0) = 1` but `exp(iq·2π) = -1`. It therefore does not define a predicate of the holonomy element as written. The proof of Theorem 6 also applies `χ_q` to a circle element although the paper has just defined its domain as the real cover and noted the descent restriction.

**Exact formal target:** `lean4/GaugeChargePhaseDescent.lean` uses Mathlib's real circle exponential, rather than a finite surrogate. It proves that the half-charge rule does not descend, and characterizes descent for every real `q`: a function on the circle with the stated representative formula exists exactly when `q` is an integer. The kernel receipt is recorded separately; the module says nothing about bundle topology or measured charges.

**Repair and price:** use integer characters of `U(1)` (with an explicit physical charge unit), or explicitly supply a lift and accept that the rule depends on that extra choice. Merely restricting to integers does **not** save Theorem 6 as stated: trivial holonomy then allows all integer charges, a proper discrete subset of the reals, while the holonomy remains trivial. The definition, the theorem, and downstream uses must be revised together.

## 7. Ordinary fundamental-group holonomy needs an additional hypothesis

**Location:** Definition 2, PDF p. 22, printed lines 493–495; visually confirmed.

An arbitrary connection does not give the stated representation of ordinary based homotopy classes. On the trivial `U(1)` bundle over `R²`, a connection with real potential `x dy` has curvature `dx ∧ dy`. A contractible unit-square loop has phase `exp(i)` (or its inverse under the opposite sign convention), while a constant loop has phase `1`. The loops represent the same fundamental-group element but have different holonomy.

**Repair and price:** impose flatness when using ordinary fundamental-group representations, or use a path-based holonomy construction with an appropriate equivalence relation. The flat restriction cannot silently replace the curved Hopf connection later used in the paper. David Duncan's [Flat connections and holonomy](https://users.math.msu.edu/users/duncan42/FlatConnectionsAndHolonomy.pdf), §1, explicitly makes this flatness hypothesis. The differential-geometric counterexample has not yet been formalized here.

## 8. Completeness is a separate premise, and classification does not select geometry

**Location:** PDF pp. 21–24 and 28, Theorems 7 and 12.

Theorem 7 explicitly assumes natural bijections from homotopy classes of maps to bundle isomorphism classes for every admissible base. Its inverse-map argument is the appropriate representability argument, subject to the chosen category and classification theorem. The surrounding prose does not derive that strong assumption from the existence of one unified gauge theory. Page 23 itself calls completeness a physical premise.

**Repair and price:** list completeness as supplied, with its full quantifiers. A classifying object classifies bundles; it does not by this theorem supply a preferred metric, contact form, connection, dynamical action, spacetime interpretation, or mass operator. Each of those needs its own node. Do not turn homotopy equivalence into a preferred geometric identification. Formalization and category-hypothesis audit pending.

## 9. Product structure groups split principal bundles over the same base

**Location:** Definition 4 and Theorem 8, PDF pp. 24–25.

For a principal `G₁ × G₂` bundle, take the two associated quotient bundles and reconstruct the original as their fiber product over the **same** base. In local trivializations, split each transition function into its two components; the component cocycle identities follow immediately, and recombining them recovers the original cocycle. Neither a product decomposition of the base nor a tensor decomposition of its cohomology is required. Consequently the proposed cohomology-of-the-base obstruction in Theorem 8 does not establish failure of this principal-bundle factorization. The factors may individually be nontrivial.

**Repair and price:** distinguish product base, product total bundle, fiber product over a fixed base, and reduction of structure group. If an obstruction to reducing a different group to a product subgroup is intended, specify that different reduction problem. GaugeFoundationChecks verifies the component cocycle equations; Mathlib already supplies fiberwise products of bundles. The global principal-bundle factorization remains the written transition-function argument, not a formalized classification theorem. A nontrivial U(1) bundle paired with a trivial SU(2) bundle over the same base is already a counterexample to an obstruction based only on nonzero first Chern class of the U(1) factor.

## 10. The proposed intersection is not an intersection

**Location:** Definition 5 and Remark 11, PDF p. 25, printed lines 610–624.

The source prints a dotted plus, g = g₁ ∔ g₂, for a vector-space direct sum. A 300 dpi crop confirms the dot that the preceding review missed; the intervening plain-plus reading is withdrawn and preserved in foundation_mapping_revision_receipt.json. The ordinary intersection is zero, while the cross bracket can be nonzero: the affine example in item 4 has disjoint one-dimensional spans but bracket span equal to the span of Y. Naming that cross bracket an intersection does not make the inclusion–exclusion equation a vector-space construction. The subtraction of subspaces in that formula is also unspecified.

**Repair and price:** define an actual matched pair, semidirect product, quotient, or another specified algebraic construction and prove the required compatibility identities. It cannot be obtained merely by renaming a bracket. The disjoint-span and nonzero-bracket witnesses are now kernel checked. The coalgebra-entwining and twisted-tensor-product analogies cited on p.25 do not supply such a construction by sharing terminology; their specific transfer to this argument remains unproved.

## 11. The elementary dictionary needs type and symmetry assumptions

**Location:** p.13:27–41, p.14:3–4, p.16:32–40, p.19:6–32.

Choosing a fiber and its allowed transition group is extra structure. A field's bare value set does not determine a unique physical gauge group, and a curved base does not by itself rule out a global frame. The scalar example must distinguish real scalar functions from charged complex scalars and sections of line bundles. A Dirac spinor requires metric/signature and spin or related lifting data; a quark's C³ color factor is not its full spinor representation. A metric is a nondegenerate symmetric form of specified signature, not an arbitrary element of the symmetric-square bundle.

**Repair and price:** make a typed table of the base, fiber, representation, transition data and admissible section conditions. Preserve the reverse reconstruction of a field from an already supplied bundle and section. The forward reconstruction is conditional on the atlas in item 1. These are written type checks, not a claim that all relevant smooth structures have been formalized.

## 12. Curvature controls infinitesimal holonomy, not all global holonomy

**Location:** Theorem 3, p.16:10–20; Table 3, p.19:10–13; Definition 2, p.22:17–30.

The coordinate identity [∇_μ,∇_ν] = F_μν is valid with the stated coordinate-vector convention. For arbitrary vector fields the invariant expression includes −∇_[X,Y]. Nonzero curvature obstructs path independence. Conversely, flatness alone does not remove global monodromy: a flat circle connection over a circle may have nonidentity holonomy. Thus a small-loop curvature calculation is not the full loop-holonomy classification. The Aharonov–Bohm effect also does not require a topologically nontrivial circle bundle over the accessible domain.

**Repair and price:** distinguish infinitesimal loops, contractible loops and all loops; specify flatness and the additional global holonomy condition when claiming path independence. The primary-source flat-connection convention is checked in [Duncan, §1](https://users.math.msu.edu/users/duncan42/FlatConnectionsAndHolonomy.pdf). The curved unit-square example in item 7 remains a written differential-geometric check.

## 13. Noether identities and the curvature Bianchi identity are not identical statements

**Location:** Remark 3, p.17:4–16; Table 2, p.18:33–34.

For a local gauge symmetry, Noether's second theorem yields differential relations among Euler–Lagrange expressions. The geometric identity d_A F_A = 0 follows from the definition of curvature. Calling both “Bianchi identities” in different settings does not identify them. Brading and Brown give the general variational identity in Theorem 2, equation (18), and the electromagnetic double-divergence identity in equation (24). [Primary derivation, pp.6–7](https://arxiv.org/pdf/hep-th/0009058).

A direct distinction uses an arbitrary antisymmetric tensor on R³ with F₁₂ = z and the other independent entries zero. Its double divergence is zero, whereas dF = dz ∧ dx ∧ dy is nonzero. This tensor is not the curvature of an Abelian potential; that is precisely why the variational double-divergence identity alone does not supply the curvature Bianchi identity. No physical counterexample to Maxwell theory is being asserted.

**Repair and price:** state the action and transformation law for the Noether identity, and separately derive d_A F_A = 0. Neither identity alone forces a nontrivial bundle. Both exist in local theories on a trivial product bundle. A full variational formalization remains open.

## 14. Gauge equivalence retains connection data

**Location:** Theorem 4 table, p.16:47, and proof, p.17:38–40; Wilson-loop formulas, p.16:41–43 and p.17:19–32.

A gauge orbit of connections is not a bare bundle isomorphism class. On the same trivial U(1) bundle over R², the potentials 0 and x dy have respectively zero and nonzero curvature. Abelian gauge transformations preserve curvature, so these connections are not gauge equivalent even though the underlying bundle is identical. The appropriate objects are bundles with connection and connection-preserving equivalences. Duncan's opening notation explicitly separates the set of connections on a fixed bundle from its gauge-group quotient.

The group-valued based holonomy depends on a point in the starting fiber, changing by conjugation under gauge changes. A trace in a specified representation is the usual gauge-invariant Wilson-loop observable. The source switches between a positive exponential and a negative path-ordered exponential; a single connection/transport sign convention is needed. Transitions between charts must be accounted for when a loop is not covered by one trivialization.

**Repair and price:** retain the connection in the dictionary, and distinguish based holonomy, its conjugacy class, and a traced observable. The global counterexample and convention audit are written checks, not kernel-checked principal-connection theory.

## 15. The Chern formula is not a universal dictionary entry

**Location:** p.16:44–46, p.17:33–37, p.18:18–20, p.25:3–12, p.27:3–8.

An integral is a characteristic number, not the cohomology class itself. Choose a unitary representation and anti-Hermitian curvature F. Expanding det(I + iF/(2π)) gives the degree-four representative

\[
c_2 = \frac{\operatorname{tr}(F\wedge F)-\operatorname{tr}F\wedge\operatorname{tr}F}{8\pi^2}.
\]

The displayed trace-square-only formula requires, for example, tr F = 0, with orientation and trace normalization specified. For a line bundle c₂ is zero, while the square of its first Chern class need not vanish. In particular, the universal line bundle restricted to CP² has nonzero c₁². The rank restriction and normalization are checked against [Hatcher, Theorem 3.2, printed p.78](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf); the determinant expansion above is the review's calculation. No characteristic-class Lean proof is asserted.

**Repair and price:** identify the representation, the relevant characteristic class, the cycle of integration and all conventions. A generic principal G-bundle does not come with an unqualified first Chern class. Similarly, the p.25 sum formula for c₁ needs an associated-bundle construction that actually has that sum law. These restrictions must propagate into the dictionary tables.

## 16. Several shell-table identifications need correction before physical interpretation

**Location:** Table 3, p.19:6–32; p.19:33–40 and p.20:3–10.

The table prints S⁵/SU(2) ≃ CP². That is not the usual Hopf quotient S⁵/U(1) = CP² and is not SU(3)/SU(2) = S⁵. Under the standard SU(2) action on the first two complex coordinates of S⁵ ⊂ C³, the third coordinate is invariant and ranges over the closed unit disk. SU(2) acts transitively on the sphere of the first two coordinates at fixed third coordinate, including its collapsed boundary case. Thus that quotient is a disk, not CP². This written counterexample specifies the action; the source would need to supply a different action and prove its quotient.

The identifications H = S³ and O = S⁷ must be restricted to unit-norm elements. S²ⁿ⁺¹ consists of normalized vectors, not every nonzero Hilbert vector: twice a unit vector is nonzero and has norm two. Projectivizing normalized vectors removes overall phase, but a ray still represents a coherent superposition. The quotient is not a measurement channel selecting a basis outcome. The existing GaugePhaseInformationLoss module proves that global-phase averaging preserves a normalized pure-state rank-one matrix, with its formal limits stated in that receipt.

**Repair and price:** fix the mathematical sets and group actions first. Then supply observables, a measurement instrument and outcome probabilities, and an independent physical identification for the CP⁴/spacetime/time claims. Table entries referring to later mass, knot, determinant and Born-rule theorems remain summaries of claims, not additional proofs.

## 17. Theorem 5's direct sum does not settle dimension or connection quantifiers

**Location:** p.20:15–28 and proof p.20:36–39; p.25:19–22.

The printed dotted-plus hypothesis is a vector-space direct sum. Therefore the zero-intersection condition is already supplied, and the preceding missing-intersection criticism is withdrawn. GaugeFoundationChecks.commuting_sectors_need_not_be_disjoint is a correct general lemma, but its overlapping-sector example does not satisfy this source hypothesis and is not a counterexample to Theorem 5. With the direct-vector-sum premise, commuting Lie subalgebras do give a Lie-algebra direct sum. That valid algebraic implication does not establish bundle triviality.

The existence proof chooses two independent coordinate directions. It needs dim M ≥ 2 for the claimed horizontal curvature example, as well as an argument extending chosen local data if the conclusion is global. On a one-dimensional base every curvature two-form is zero, even for a non-Abelian structure group. Finally, noncommuting subalgebras allow some nonzero cross terms; they do not force every selected connection to have one. Setting the second local potential to zero makes its cross bracket zero. The module checks that algebraic zero case, while the base-dimension statement remains a written differential-form argument.

**Repair and price:** separate the universal zero-bracket statement, the existence of one coupled local potential, and the behavior of a given connection. Do not let “coupled algebra” silently become “every connection has interaction curvature.”

## 18. Projected sector forms are not automatically separate principal connections

**Location:** Theorem 5, p.20:15–34; Theorem 8, p.24:38–43.

The source declares A_i ∈ Ω¹(P,g_i) on the full principal G-bundle P. A connection form on P must reproduce every fundamental vertical generator in g and satisfy full G-equivariance. A projection to a proper summand does not in general satisfy those requirements as an independent connection on P; the projection also need not commute with the adjoint action. In a genuine product-group bundle, projected forms can instead descend to connections on the associated factor bundles. Alternatively the curvature expansion can be stated directly for local Lie-algebra-valued potentials.

**Repair and price:** specify which total bundle each form belongs to, or restrict to local potentials and give the extension theorem. The algebraic expansion of dA + ½[A,A] is retained. Nothing in this repair turns local product structure of a Lie group into global triviality of a bundle.

The holonomy product on p.24 also needs a qualifier. For each fixed loop, parallel transport in a product connection is the pair of factor transports. If Hol(A) denotes the entire holonomy group, its image need only be a subgroup of the product of factor holonomy groups. For equal flat circle connections with generator holonomy −1, the joint image is {(1,1),(−1,−1)}, while the product of the two factor images has four elements. State the pathwise identity, or add an independent-realizability condition before claiming equality of holonomy groups. This is a written group-image counterexample, not a newly formalized flat-connection construction.

## 19. Charge characters, Chern periods and loop phases must remain distinct

**Location:** p.18:24–29, p.19:12, p.21:41–44, p.22:31–46.

The established integer-character descent condition applies to U(1) representations even on a trivial bundle. It is not produced only by nontrivial holonomy. A first Chern number one describes an integral over a two-cycle; it does not say that a fiber twists once around every base loop. CP¹ is simply connected, yet the curved Hopf connection can have nonidentity holonomy around contractible loops. The claim that all quantum numbers are the same c₁ then needs separate representation, normalization and observable maps.

The Möbius analogy does not require every function to be even in the fiber coordinate at fixed base angle. On the standard covering description, the compatibility condition is f(θ + 2π,y) = f(θ,−y); for example y cos(θ/2) obeys that identification and is odd in y. Also the p.21 list must distinguish monopole first-Chern sectors from the usual second-Chern instanton charge; writing all such examples as c₁ = n is not a sufficient specification.

**Repair and price:** revise Definition 2 and Theorem 6 together, identify the topological cycles and representation characters, and supply each physical charge assignment. The already checked real-circle descent theorem and the reconstructed appendix's conditional holonomy kernel remain separate results.

## 20. Representability is a valid conditional route with a larger import bill

**Location:** p.21:19–44, p.22:3–15, Theorem 7 p.23:23–42 and p.24:3–17; Theorem 12 and Corollary 4 pp.28–29.

Theorem 7's inverse-map proof uses the natural bijections at B and BU(1). Both must be objects of the chosen category, and the pullback classification theorem must apply there. With those hypotheses the standard uniqueness argument is sound. The reconstructed GaugeAuthorForcingCore classifier already checks the corresponding conditional composition reasoning; it is not a proof that the physical configurations of this paper satisfy those hypotheses.

The source itself calls unification a defining commitment on p.21 and completeness a physical premise on p.23. These admissions should be retained. They do not follow from the existence of electromagnetism. Realizing all bundle isomorphism classes also does not realize all connections, sections or dynamical solutions. Homotopy equivalence of bases permits comparison by pullback; it is not literal bundle isomorphism over an unchanged base or a preferred metric/connection.

Corollary 4 explicitly adds indecomposability as an assumption, then reasons from a proposed sector factorization to a product base. The latter step does not follow: the factor bundles in Definition 4 have the same base. Z[c₁] does not forbid adding a trivial independent factor over that base. If indecomposability is supplied, a no-factorization conclusion may restate that premise; it is not thereby derived from charge quantization and completeness alone. A failed prediction of this particular model would test this model and its premises, not every possible unified theory without an exhaustive uniqueness argument.

**Repair and price:** state the category, its objects and naturality precisely; retain completeness and any independent-sector exclusion as supplied; prove each geometric and physical specialization separately. On p.25 the tensor-only integral Künneth formula also needs its torsion hypotheses. The absence of ring idempotents is not by itself a theorem about arbitrary tensor decompositions or sector reductions.

## 21. Topological invariance has a valid scope, but maps are not homotopy classes

**Location:** Theorems 10–11 and Example 1, pp.26–27.

Changing a connection on a fixed bundle or applying a bundle automorphism preserves the bundle's isomorphism class. A genuine homotopy of classifying maps preserves its homotopy class. These narrow statements and the fundamental-group distinction between S³ and S² × S¹ are retained. The word “operator” needs a specified type; arbitrary maps need not be homotopy equivalences. A continuous bijection is not a homeomorphism without a continuous inverse or sufficient domain/target hypotheses.

The statement that a constant map is homotopic only to itself is literally false. H(t,x) = tx is a continuous homotopy from the zero map R → R to the distinct identity map. GaugeFoundationChecks constructs this actual Mathlib homotopy and proves the maps unequal. The repair is “only to maps in its own homotopy class.” The set [B,BG] is generally a pointed set, not a group with an automatic discrete topology; a chosen zero label denotes the trivial class. For π₀ the product formula is about components, not homotopy groups, and π₁ need not be Abelian. The homology Künneth splitting on p.26 is noncanonical under the usual hypotheses, and the listed invariants are not a complete classification of arbitrary bundles.

**Repair and price:** restrict all transformations to the category in which the stated invariant is preserved, and distinguish a map from its equivalence class. No theorem quantifying over every unspecified “operator” has been established.

## 22. Zero characteristic class does not mean zero local curvature or every flux integral

**Location:** p.27:3–8 and p.27:30–43; Remark 13, p.28:3–9.

Page 27 correctly says that a trivial bundle can have locally nonzero curvature. This directly limits the earlier claims that product structure eliminates field strength or all interaction. Positive-degree Chern classes of a trivial complex vector bundle vanish; the assertion c_k = 0 “for all k” must exclude c₀ = 1. A degree-zero invariant polynomial is similarly not forced to vanish.

For U(1), a global potential gives F = dA in a chosen convention. Its integral over a closed two-cycle is zero by Stokes. The formula ∫_B dA = 0 needs the right dimension and no boundary contribution or appropriate falloff. For A = x dy on the unit square, the integral is one and equals the boundary integral; the bundle is still trivial. Neither this flux nor a nonzero local curvature is a nonzero first Chern class.

**Repair and price:** write the positive degree, the cycle, the real/imaginary curvature convention, and the boundary conditions. Retain the valid fixed-bundle invariance statement. No physical impossibility follows merely from choosing a trivial bundle.

## 23. Figure 3 and the opening definitions need a limited interpretation

**Location:** p.13:12–18 and Figure 3, p.14:5–12 plus embedded text.

A fibration's homotopy lifting property must be specified; merely saying it preserves homotopies is not a definition. Complex Hopf fibrations have base CPⁿ, which is a sphere only in the n = 1 case among positive n. Figure 3 correctly specializes to S¹ → S³ → S² and describes disjoint inverse-image fibers. Its displayed implication x ∈ π⁻¹(p) ⇒ π(x) = p is transcribed with the implication arrow, not an equality between a point and a set. The drawing explicitly says it is a schematic projection, so apparent crossings of its colored curves are not evidence against disjointness in S³.

The field-line identification is a separate physical statement: integral curves of a vector field and fibers of a bundle are different constructions unless a map identifying them is supplied. The Clifford-torus description needs the limiting circle fibers at the endpoints; “nested tori” is a schematic foliation description, not a proof that every fiber is an ordinary field line.

**Repair and price:** preserve the correct level-one diagram, define the homotopy lifting property and provide any intended field-line correspondence. The separate foundation_visual_transcription.json preserves the raster text without inventing raw extraction coordinates.

## 24. The comparison tables are a ledger of claims, not independent derivations

**Location:** Tables 2–3, pp.18–19.

Table 2's charge-quantization row points to Definition 1 although the actual holonomy/charge definition here is Definition 2. It also compresses “commuting product gauge groups” into “topologically trivial,” repeating the group/bundle conflation rather than adding evidence. The source-current row needs an actual field equation and source definition. The new potential, mass, generation, gravity and Beltrami rows import later statements whose evidence is in the corresponding reviews.

**Repair and price:** preserve printed references as source references, resolve them separately, and assign an atomic assessment to each table entry. Table 2's footer overlap and Figure 3's raster text must survive the source-faithful edition work. The 335-assessment foundation ledger now maps every one of the 720 raw fragments and the selected Figure 3 text, with distinct source references and asserted-inference links. Final atomic completeness and semantic support remain open.

## Dependency consequences and limits

The paper's own arrows from Theorem 6 and Theorem 7 to Theorem 12 are retained in `claim_dag.json`. An arrow records a cited dependence, not a valid implication. Failure of one offered proof does not prove its downstream conclusion false; it leaves that route unsupported. Independently claimed later proofs must still be inspected.

The introduction is now provisionally mapped and pp.13–29 are visually inspected. The foundation ledger and graph integration are now recorded. Next: complete the earlier partial ranges and final atomic-completeness audit. Later spectrum, generation, cosmology, anomaly and ultraviolet claims have separate provisional reviews, but no whole-theory certification follows from those passes. The exact numeric replay retains its stated cached-dependency provenance limit. No global no-parameter claim has been certified.

## Lean and Bayesian appendix continuation

The formal_bayes_pending_review.md continuation checks the reconstructed conditional classifier and ring/holonomy kernels without promoting them to physical completeness. The Bayesian appendix is now read: its listed counts total 22 rather than 30, its residual vector and covariance are absent, its likelihood convention and category factors are inconsistent, and its posterior gap is arithmetically wrong. The valid conditional lower bound is retained. Eight earlier ledger assessments preserve their prior versions alongside these findings; the introductory/foundation fragment and full physical-specialization audits remain open.
