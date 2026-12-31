# Group, gravity and initial spectral claims: substantive review

Status: provisional review, awaiting human review. All 748 extracted source fragments on PDF pages 30–49 have now been read against all twenty page images; Figure 6 was also inspected at higher resolution. The earlier 47-entry reading note is preserved in group_gravity_reading_receipt.json. The current ledger contains 329 provisional assessments, retaining all 47 earlier identifiers and their assessment histories. Its bidirectional mapping covers 672 substantive fragments and classifies 76 layout fragments. Nineteen assessments have visual anchors only. Final semantic atomic completeness remains open.

The findings distinguish valid conditional mathematics, incorrect statements, missing hypotheses, and supplied physical identifications. Eight new Lean declarations check bounded algebraic points. Existing derivative, Hessian, determinant, charge-descent, torsor and spectral results are reused. Neither this pass nor any finite witness certifies the full geometric or physical theory.

## 1. The shell diagram and electromagnetic identification (p.30)

The coordinate inclusions of odd unit spheres and complex projective spaces are valid after choosing compatible coordinates. Figure 4 mixes three different assertions: round isometry groups, selected real forms, and gauge-sector labels. Its caption gives SO(k,k+2), while its S9 annotation gives SO(9,1); these are not the same formula at k=4. Its uniform SU(k+1) caption also gives SU(1) at k=0, whereas the table correctly labels the circle U(1). A corrected diagram must state the exceptional circle case and the actual signature rule. No particular noncompact real form is selected by a complexified orthogonal group alone.

Corollary 5 inherits the failed charge-implies-nontrivial-holonomy argument and the supplied completeness premise already audited in foundation_review.md. Integral characters of U(1), an integral Chern class, its evaluation on a specified cycle, and a particular connection's holonomy are distinct. The standard electromagnetic connection model is a physical input. A universal bundle classifies pullbacks under the stated classification hypotheses; it is not automatically the actual electromagnetic configuration over physical spacetime.

## 2. Theorem 13: transitivity, effectivity and stabilizers (p.31)

The theorem does not state all hypotheses used in its proof: connectedness and effectivity are introduced there, and an action preserving the chosen round metric is needed to embed it in SO(4). A compact smooth action can be conjugated by a non-isometric diffeomorphism; effectivity survives while preservation of the fixed round metric need not.

For the standard action U(2) on the unit sphere in C², transitivity follows by extending any unit vector to a unitary basis. An element fixing every unit vector fixes the standard basis and is the identity, so the action is effective. The stabilizer of (1,0) is diag(1,z), a nontrivial U(1). A stabilizer fixes one point; an ineffective factor fixes every point. They cannot be substituted for each other.

The action of SU(2)×U(1) through (U,z)↦zU has a finite diagonal kernel, not a whole trivial factor. Each factor acts nontrivially. Thus the proof's exclusion of all higher-dimensional cases fails. The undefined “independent bundle factor” condition prevents treating U(2) as an unconditional counterexample to every possible repaired theorem. The price is a precise action/bundle predicate and an actual classification under it.

The dimension-three list also omits the torus before transitivity has excluded it; zero-dimensional isotropy does not by itself mean trivial isotropy. A connected covering of the simply connected S³ could repair the latter step, but that argument must be supplied.

## 3. Which SU(2) contains which Hopf circle? (pp.31–32)

Definition 6 later specifies scalar multiplication on C². The scalar matrix zI has determinant z², so the full scalar Hopf circle is not a subgroup of the standard complex-linear SU(2). For z=i its determinant is −1. GaugeGroupGravityChecks.scalar_phase_determinant and scalar_i_not_in_standard_su2 check these exact statements.

A different real quaternionic action can contain the circle. That possibility is preserved: the finding is about identifying the particular action, not a claim that no circle embeds in SU(2). The proof must distinguish left/right quaternionic actions, the standard complex-linear action, and the action that preserves the stated contact structure.

## 4. Remark 14: subgroup restriction preserves equivariance (p.31)

If B(g·v)=g·B(v) for all g in G, the same equation holds for every element of a subgroup H. GaugeGroupGravityChecks.equivariance_restricts_to_subgroup proves this using Mathlib subgroup actions. Restricting a representation can make it reducible, but does not change the eigenvalues of the fixed operator. Additional invariant perturbations might split degeneracies; they require a new operator or dynamics.

The full orientation-preserving round isometry group is SO(4), not a single SU(2). SO(3) is a quotient of SU(2), not the proper subgroup just discussed. Excluding its conjugation action, or observing that half-integer representations do not descend, requires the specified action/representation and does not prove every claimed physical multiplicity.

## 5. Theorem 14 and determinant phase (pp.31–32)

SU(3)/SU(2)≅S⁵ is a valid homogeneous description. It does not identify an arbitrary smooth transitive action with the standard unitary one. The conclusion G⊆U(3) needs a linear unitary realization. The determinant-circle exact sequence and the scalar central circle are also different maps: on scalar matrices det(zI)=z³.

The displayed central quotient of SU(3)×U(1) is not a proof of an independent factor in an arbitrary principal bundle. Once G is a closed subgroup of SU(3) with stabilizer SU(2), dimension gives dim G=8 and establishes the intended connected conclusion. The missing step is the restriction to that ambient group. This review does not assert that the bare homogeneous-space classification conclusion is false.

## 6. Holonomy, Chern number and Chern–Simons data (p.32)

The displayed exp(2πic1) at c1=1 is the identity phase. Nonzero integral flux on a closed two-cycle is not a nonidentity phase accumulated around every closed loop. Constant paths have identity transport; small loops have flux-dependent transport. A fiber itself is not a base loop with intrinsic connection holonomy. Nonzero universal c1 does obstruct flatness here because its real cohomology image is nonzero; a blanket claim for arbitrary torsion Chern classes would need qualification.

The Chern–Simons expression requires a Lie algebra and invariant pairing, normalization, and a global definition modulo the appropriate periods. Level quantization has hypotheses; a chosen c1=1 does not determine k=6. The stated S³ SU(2) partition function needs its level and framing/normalization conventions. Its existence does not identify a quadratic norm action with Chern–Simons: the former uses a metric and has a different variational operator. These are separate obligations, not consequences of “twist.”

## 7. Theorem 15: what the gravity citation actually supplies (pp.32–33)

Witten's original paper distinguishes Euclidean ISO(3), SO(4), and SO(3,1), depending on cosmological constant; positive-curvature Euclidean gravity uses the SU(2)×SU(2) cover. Its Cartan formulation includes a coframe and connection, and discusses degenerate coframes. This does not establish general gravity from a single SU(2) connection or recover four-dimensional Einstein dynamics from a spatial shell. See journal pp.72 and 75 and §2 of [Witten](https://www.fis.uc.cl/~mbanados/Cursos/TopicosRelatividadAvanzada/Witten2.pdf).

The manuscript calls the theory Euclidean SU(2), then writes the Lorentzian six-dimensional algebra iso(2,1). These are not interchangeable. One must specify dimension, signature, cosmological constant, invariant pairing, coframe and admissible configurations. Identifying the n=1 shell as physical space is another supplied premise.

## 8. Curvature is not torsion; torsion-free is not Einstein (p.33)

With a specified Cartan connection, F=RᵃJₐ+TᵃPₐ is the standard decomposition, with a cosmological term when applicable. But a U(1) Chern class supplies neither a coframe nor a canonical map into translations. A nonzero Lie algebra map from u(1) to an Abelian translation line need not integrate to a nontrivial homomorphism U(1)→R³: a compact subgroup of the additive vector group is trivial.

The printed Tᴬ=Dωeᴬ+Πᴬ(A_U(1)) adds a two-form to a one-form. Replacing A by F would fix form degree only, not establish the map, gauge covariance, or noncancellation. A nonzero summand also does not prove that the sum is nonzero.

A Levi–Civita connection is torsion-free for every Riemannian metric; most metrics are not vacuum Einstein solutions. For example the product of a round S² and a flat line has Ricci eigenvalues (1,1,0) at unit radius and is not Einstein. Deriving field equations needs an action and variation. Naming torsion a graviton or a massless n=0 mode additionally needs a linearized mode and observable map.

## 9. Metric and time construction (pp.34–35)

An affine CP¹ coordinate is not canonical. For the chosen Fubini–Study geometry its metric is proportional to |dz|²/(1+|z|²)², not the flat expression on an entire chart. Pointwise normal coordinates do not repair that global statement. On S³ the contact distribution has real rank two; the total manifold has dimension three. Taking its two projected base coordinates as an independent complex time adds dimensions rather than deriving them.

A product S³×C and its real form require an explicit extension and real structure. The coordinate change z↦iz changes which axis is called real. Real-valued observables alone do not select τ=0. A real pullback/quotient of a positive-definite metric cannot create a timelike direction; GaugeSpectralReductionObstructions already records the corresponding nonnegative-form obstruction. Wick continuation is extra analytic structure.

SO(1,3) is not the split real form of SO(4,C); SO(2,2) is. The literal quarter-turn t↦it squares to −t, not t; two new Lean lemmas check this. Describing a map on the complexified Lie algebra instead requires defining that map and its brackets, not calling the coordinate substitution an involution.

Spatial SO(4) isometries of S³, local SO(4) frame rotations in four Euclidean dimensions, and local Lorentz frames are different actions. The spatial product isometry group does not thereby mix time with a spatial coordinate. Disconnected reflections also need exclusion when writing a full isometry group. Analytic continuation of all predictions requires domains, reconstruction hypotheses and observables.

## 10. Physical shell assignments and cutoff (pp.35–36)

The shell-to-particle table, atomic-observer argument for 3+1 dimensions, and assignments of confinement and flavor to extra shell coordinates are physical hypotheses. Standard observations of quarks or neutrino oscillations do not independently verify those assignments. A coset SU(n+1)/SU(n) is a homogeneous manifold, not generally a principal structure group.

Finite S⁹→CP⁴ is not the universal U(1) bundle over all bases. It may classify a bounded-dimensional class under appropriate hypotheses. The absence of an assigned Standard Model role for SU(6) does not prove an experimental energy threshold. The printed suppression and the claimed exponentially growing spectral gap are different quantities; the eigenvalue, determinant-to-weight and energy conversions must be established. The later spectral and numerical reviews already record failures of the asserted determinant/suppression formulas. “No free parameters” must also account for the introduced stiffness κ and scale/anchor choices.

## 11. Theorems 16–18: algebra, dynamics and fiber twist (pp.36–37)

The narrow point in Theorem 16 is correct: an abstract commuting direct sum does not, by itself, specify spacetime derivatives or Maxwell dynamics. It does not follow that overlap is necessary. With a U(1) connection, dF=0 follows locally from F=dA independently of internal/spacetime generator overlap; the sourced equations require an action/source prescription. The prior scope_overreach label concerns that broader use, not rejection of the narrow statement.

Theorem 17's first implication is false: a common nonzero central generator has no nonzero commutator. The new centralLine and central_overlap_without_nonzero_bracket use actual Mathlib matrix Lie subalgebras. They formalize an algebraic counterexample to the unqualified implication; no physical “spacetime” interpretation is asserted for those subalgebras. Even a noncentral common generator does not select an irreducible representation or differential field equation.

Theorem 18 again substitutes an individual fiber's supposed internal twist for global gluing and connection transport. Its flux is evaluated on a chosen two-cycle; nonzero c1 does not make its evaluation nonzero on every cycle. The torsor and charge-descent checks in the earlier modules remain the relevant reuse.

## 12. Figures 5–6 and the missing total group (pp.37–38,41)

The diagrams expressly describe schematic projections; overlaps in the drawing are not evidence of invalid high-dimensional embeddings. The missing mathematics is the map identifying a further Hopf total bundle “within the base,” and the relation between transitive shell actions and the asserted gauge group.

Figure 6 explicitly displays U(1)×SU(k+1), while the nearby text rejects a product. For the natural combined complex-linear action this product has a diagonal finite kernel; its effective image is U(k+1). This observation also exposes the ineffective-factor error in Theorem 13. It does not establish the separate “entwine” structure.

Page 38 prints a dotted-plus direct vector sum. It must not be misread as a plain sum lacking disjointness. Nevertheless no cross brackets satisfying Jacobi, group integration or principal action are constructed. Approximation signs need a defined map and approximation criterion. A finite-dimensional structure group does not have “the topology of the Hopf bundle itself” without specifying which object and equivalence. A principal Hopf bundle's stated structure group remains U(1).

## 13. Theorem 19: central-extension obstruction (pp.38–39)

A lift obstruction in H²(B;Γ) is meaningful for a specified central extension and specified principal quotient-group bundle. The reduction of the generator of H²(CP∞;Z) is indeed nonzero modulo 2 and 3. The missing bridge identifies that particular class with this bundle's obstruction.

The universal wording is false: the trivial quotient-group bundle over CP∞ lifts to the trivial covering-group bundle. Even starting with a nontrivial Hopf circle bundle does not fix the problem: extending it along a circle homomorphism into the covering group and then quotienting gives a quotient bundle with a lift by construction. One must supply a different specific induced bundle and compute its class. Base cohomology alone cannot force every bundle's obstruction to (1,1).

## 14. Theorem 20 and Coleman–Mandula (pp.39–40)

The electromagnetic and unification axioms do not derive the natural bijective representability required for the classification conclusion. “Every admissible topology” requires a separately defined class of admissible objects. The gauge, torsion, nonfactorability and boost conclusions inherit the preceding failures. Repeating them as a dependency chain is not an independent proof.

The original [Coleman–Mandula paper](https://www.physics.mcgill.ca/~keshav/675/colemanmandula.pdf), p.1251, lists S-matrix symmetry, Poincaré inclusion, spectrum, analyticity, scattering and regularity assumptions. A trivial direct-product principal bundle is not one of them. An actual model without the required scattering setup may lie outside the theorem, but the paper must show that against the real hypotheses. A compact internal shell alone says nothing about physical asymptotic scattering. No claim that Coleman–Mandula refutes this incompletely specified model is made here.

## 15. Theorem 21: retain the full universal-connection construction (pp.41–42)

The faithful unitary embedding and universal Stiefel connection are appropriate named imports. The 1961 full article endpoint still returns HTTP 403. However [Narasimhan's primary 1962 report](https://dml.cz/manakin/bitstream/handle/10338.dmlcz/700905/Toposym_01-1961-1_68.pdf), p.286, explicitly states universality for bounded-dimensional differentiable bases, universality of the natural Stiefel connections for unitary bundles, and the compact-group construction by unitary embedding. This verifies the stated existence import, not every detail of the inaccessible full proof.

A Plücker point retains its rank-r plane. Keeping the embedded Grassmannian, its tautological rank-r bundle and universal connection, the classifying map, and the G-reduction can retain the non-Abelian data. The prior determinant witness does not refute this stronger construction.

Keeping only the pulled-back Hopf line bundle loses the frame transformation's SU(r) information; GaugeDeterminantInformationLoss proves noninjectivity for actual SU(2). A non-Abelian G-reduction is a reduction of the U(r) bundle, not of a principal U(1) bundle. Also a bundle homomorphism covering a classifying map is not automatically an embedding of the original base or total bundle. The repaired theorem should state precisely the pullback realization with retained rank-r data. Corollary 6's uniqueness still depends on the failed forcing theorem.

## 16. Division-algebra and nesting statements (pp.42–43)

The norm-only identifications of unit quaternions with S³ and unit octonions with S⁷ are appropriately limited. They do not recover multiplication, and the text explicitly says so. Pairing real coordinates gives the asserted sum of squared complex norms.

Definition 6 and Proposition 1 give the usual scalar action and quotient. Freeness follows from a nonzero coordinate. The local section expression is invariant under changing a nonzero homogeneous representative, and the displayed transition ratio is consistent with s_b=s_a g_ab. Chern number ±1 needs a choice of orientation and tautological/dual convention; nontriviality is restricted to n≥1. The n=0 case is the trivial circle bundle over a point.

Coordinate inclusions preserve the scalar action and the pullback bundle. The twistor factorization also requires compatible quaternionic/complex action conventions. CP²'s effective connected holomorphic isometry group is PU(3), while SU(3) acts with its central kernel; distinguish an acting cover from the effective isometry group.

## 17. Part II roadmap and claim table (pp.44–45)

The nineteen table rows are claims and references, including standalone theorem numbers, not disposable layout. They repeat uniqueness, dynamics, spin, gravity, exact solvability and no-parameter assertions that require their own later evidence. The prior torsion-quadratic review already distinguishes separated contractions from simultaneous frame invariance. GaugeTorsionQuadraticObstruction proves a second positive invariant matrix quadratic form under the latter action. This is a bounded representation-level obstruction with its global geometric bridge stated, not an indiscriminate rejection of every possible restricted uniqueness theorem.

The table cannot replace the derivations. Its “H chosen” entry also needs reconciliation with its “no free choice” chain.

## 18. Hodge identification and the norm action (pp.45–46)

For a fixed oriented Riemannian three-manifold, Hodge star identifies two-forms and one-forms and preserves the appropriate norm. Internal vector/adjoint indices must remain in the coefficient bundle and its metric. Smooth forms on compact S³ are square integrable; arbitrary L² forms need weak-derivative domains before applying d.

For A=*T with A as the independent variable, equation (9) is α‖A‖². Its Hessian is twice α times the L² inner product, not curl. GaugeNeutrinoModeObstructions.norm_squared_hessian and norm_squared_hessian_apply already prove the Hilbert-space statement. If instead T depends on a coframe or connection, that dependence must be differentiated and the different variational problem specified.

## 19. Curl, self-adjointness and time evolution (pp.46–47)

On closed oriented S³, the properly realized curl *d on coexact one-forms is self-adjoint and squares to the nonnegative Hodge Laplacian. Curl is not elliptic on all one-forms; the constrained coexact statement needs its domain. These are valid conditional geometric imports.

They do not select a time equation. For a real eigenvalue λ, equation (12) gives a(t)=a₀exp(−κλt). Its second derivative is +(κλ)²a, exactly as equation (13) prints with Δ=dδ+δd. This is exponential, not oscillatory. GaugeDarkSectorObstructions.exponentialScale_deriv and exponentialScale_second_deriv apply directly with H=−κλ. Positive_constant_H_accelerates supplies the nonzero positive second-derivative witness.

A complex skew-adjoint generator −iκB, or the separately supplied equation a''+κ²Δa=0, yields oscillations. Either changes the dynamics and needs its action, domain and physical interpretation checked. The printed “wave” label cannot change the sign.

## 20. Hodge decomposition and winding sectors (p.47)

The exact/coexact/harmonic decomposition is valid with the stated compact closed Riemannian assumptions. H¹(S³)=0 removes harmonic one-forms. The one-form dφ is unique in the decomposition; φ itself is determined only up to a constant. Exact forms have zero curl and helicity. On the coexact sector zero curl would make the form harmonic, hence zero here.

A circle decomposition is indexed by all integer weights. Positive weights alone require an additional restriction; for real fields the negative weights are conjugate partners. The standard Hopf contact form is invariant under the circle, co-closed and therefore coexact on S³, giving a nonzero weight-zero example. Its familiar curl eigenvalue is ±2 with radius/orientation convention. Existing circle Fourier lemmas establish all integer weights on the circle, but are not alone a formalization of this S³ example.

The local formula a_n(x)e^{inθ} needs transition laws because θ is not global on a nontrivial Hopf bundle. Associated line-bundle sections are the correct global formulation.

## 21. The action changes at the sector decomposition (p.48)

Orthogonality gives α∑‖A_n‖². It does not insert B_n into the diagonal terms, remove α, impose a finite generation cutoff, or restrict to torus-knot orbit types. The boxed formula is a different action unless an additional derivation is supplied. For a unit eigenvector it weights the norm by λ instead of α, so the two quadratic forms disagree whenever λ≠α. Including both curl helicities also removes positivity of this helicity-type quadratic.

A winding number is a representation weight, not automatically an orbit knot invariant. A family of fields constrained by knot type need not be a vector subspace. Independent stationarity and a saddle-point mass require a defined variational domain, measure, normalization and observable map.

## 22. Restriction and operator uniqueness (p.48)

Pullback of forms commutes with d. It does not generally commute with Hodge star across dimensions, the codifferential, curl, or spectral projectors. Restriction can also vanish. To infer a nonzero S³ Beltrami mode from a higher-shell mode one needs a typed restriction/intertwining theorem and nonvanishing. A scalar function does not become a vector-field flow without an additional operation.

The literal uniqueness conditions also permit B+cI for real c: this remains first order, self-adjoint, isometry-equivariant and has the same principal symbol. A principal-symbol normalization or exclusion of zeroth-order terms must be explicit. Even unique symbols do not establish physical mass identifications. These are written operator arguments; a full manifold-operator formalization remains open.

## 23. Figure 7: a basic horizontal field is not the asserted nonzero eigenflow (p.49)

The figure explicitly writes v=∇Φ×ξ with Φ=φ∘π and ξ the unit fiber direction. It does not say v=∇Φ; an exact-gradient objection would misread it.

For the standard round Hopf metric, Φ and ξ are circle-invariant. Thus v is horizontal and invariant, and its dual one-form β is basic: β=π*η. Then dβ=π*dη is horizontal of degree two, so *dβ is vertical. If *dβ=λβ with λ≠0, the horizontal and vertical parts force β=0. The new horizontal_vertical_eigenvector_zero checks this last pointwise step; basic-form descent and the Hodge identification remain a written geometric proof. Equivalently β∧dβ is the pullback of a three-form on the two-dimensional base and vanishes, whereas a real nonzero Beltrami field would give λ|β|² volume.

General horizontal curl eigenfields need not be basic. The finding is restricted to the displayed basic-potential construction, not all horizontal fields. The Moffatt–Kedia attribution needs a precise construction with matching metric, manifold and hypotheses before it can support this figure.

## 24. Torsion, potential and vertical distribution (p.49)

Hodge star alone does not enforce coexactness. A simple counterexample is T=*df for a nonconstant smooth function on closed S³: *T=df is nonzero exact and therefore cannot also be coexact. To obtain coexact A=*T one needs the appropriate closure condition and absence of harmonic component; internal bundles require covariant versions and their hypotheses.

A tensorial torsion form transforms homogeneously, whereas a connection potential has an inhomogeneous gauge term and reproduction/equivariance requirements. Applying star does not by itself supply a connection or identify its frame bundle. A reference connection plus a correctly typed tensorial difference is a possible additional construction.

Definition 7's vertical distribution ker dπ is canonical for a smooth principal bundle, and fibers are G-torsors. Identifying those fibers with measured field lines is additional physics. A horizontal distribution is complementary tangent data; it is not, by itself, the total frame bundle.

## Evidence, repair order and remaining work

First define the action, structure group, principal bundle, connection, coframe, metric and variational variable consistently. Then state the universal-connection/pullback theorem with all retained data. Only after that can corrected dynamics and spectral-to-observable maps support particle or gravity claims.

group_gravity_lean_receipt.json records eight new declarations and allowed axioms. It also binds the unchanged existing modules reused above; their prior kernel receipts are not presented as new builds. group_gravity_visual_transcription.json preserves text embedded in Figures 4–7. transcription_corrections.json adds equations verified against these pages without altering source_transcription.md.

The source graph now records the provisional pp.30–49 mapping, including all nineteen roadmap-table rows and 37 figure-text records. The separate mapping revision receipt preserves the earlier review, ledger and figure records, including the corrected eighteen-to-nineteen table-row count. Printed references, reviewer-associated arguments, source assertions and visual locations remain distinct. The remaining initial mapping gaps are pp.56–65 and pp.86–95. Full semantic atomic completeness, citation support, geometric/physical specialization and the final source-faithful edition remain open.
