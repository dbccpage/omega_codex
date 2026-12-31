# Torus modes, determinants and framing: PDF pp. 106–115

The extracted text and rendered images of these ten pages have been inspected. This document records preliminary findings alongside 111 provisional atomic assessments in the adjacent claim ledger. All 447 substantive extracted fragments are mapped; 20 repeated headers/page numbers are classified as layout. This does not certify final atomic completeness. Theorem 51 continues on p. 116, now assessed in mass_formula_pending_review.md. References below use PDF page and extracted fragment number from `source_units.jsonl`.

## Theorem 47: construction asserted, not supplied

At 106:6–9, a highest right weight is treated as a one-dimensional field eigenspace. In scalar Peter–Weyl, Vₙ⊗Vₙ* retains a left multiplicity n+1 after a right weight is fixed. One-forms require the cotangent representation and the coexact constraint as well. A simultaneous weight specifies how a field transforms under torus translations; it does not specify the slope of its own trajectories. No vector field is displayed from which the stated ratio n/2 can be calculated.

There is a stronger compatibility problem with Definition 12. A real field that preserves the standard Clifford foliation and is linear with constant angular velocities on each torus has, away from the two core circles, the form

    X = f(r) ∂θ₁ + g(r) ∂θ₂.

It is invariant under both angular translations. The left/right maximal torus generates the same translation action, so this field has torus weight zero. It cannot simultaneously be a nonzero field of the claimed nonzero right weight. Complex weight eigenvectors are legitimate spectral data, but their complex phases do not themselves define a real flow. Taking real parts generally destroys the asserted one-dimensional weight condition. A different meaning of weight, coordinates or realification would need an explicit definition and proof.

Step 2, 106:10–17, does not construct the field either. Smoothness at the two degenerate circles and co-closedness are necessary conditions, but they are not a proof of the curl differential equation in the interior or of existence and uniqueness for prescribed data on one torus. Saying that dimensions 3, 8 and 15 are sufficiently constrained supplies no equations, rank computation, field or regularity check. Those dimensions do match the first three positive curl eigenspaces under one indexing convention; that numerical fact does not prove the claimed extension.

**Repair cost:** specify a real, globally smooth field, compute its curl and divergence with the chosen metric, prove the endpoint regularity and compute its actual closed orbits. Resolve the nonzero-weight/invariant-flow conflict before using an existence theorem. No such differential-geometric construction has been formalized in this increment.

## Theorem 48, Theorem 50 and the generation count

At 106:19–29, fixing only the right weight does not fix the left weight or a trajectory slope. The preceding missing construction cannot be replaced by a one-dimensionality assertion. For even n, the notation T(2,n) denotes a two-component link; each individual periodic orbit is one component, not the entire link. For n=2, each component is an unknot. A configuration of two orbits must be distinguished from the observable attached to one orbit.

The unnumbered corollary at 106:39–42 repeats the complete forced-ladder claim. It is a substantive named claim even though the original heading inventory did not capture its unnumbered label.

Theorem 50 at 107:3–16 supplies no obstruction calculation for level four. It repeats that global extension fails and then cites the classification of low-crossing knots. A knot table cannot prove that a curve is a periodic orbit of a specified curl eigenfield, and crossing number has not been related to the spectral level. Even a correct fact about the figure-eight complement's hyperbolic volume does not fill either gap. The asserted uniqueness/minimal-volume comparison requires its precise class and the cited theorem; that external comparison is not yet independently checked here.

Corollary 17 assigns the figure-eight sector to a graviton and excludes a fourth fermion generation. Neither spin nor a particle-identification map follows from the change of knot-complement type. The earlier claims of dynamical instability and total decay width also remain unrepaired. This is an unsupported physical selection step, not a consequence of the printed construction.

## Fourier sectors and the Gaussian: pp. 107–108

Equation (53) omits zero and negative Fourier weights while claiming to decompose any coexact one-form. The standard Hopf contact one-form is a nonzero invariant coexact form on round S³, so it supplies a missing weight-zero mode. Real fields also require the conjugate relation between opposite weights. A nontrivial Hopf bundle requires local angles with transitions or an invariant associated-bundle formulation.

Fourier orthogonality diagonalizes a quadratic only when the operator and pairing have the appropriate symmetry. An arbitrary quadratic can couple distinct modes. In the geometric curl case, the isometric circle action can give the needed commutation, but that hypothesis and the correct Hermitian or real pairing must be stated. Quadratic form alone does not establish it.

The real Gaussian over all signed curl modes still diverges along negative directions. Removing zero modes and regularizing an infinite product do not repair that positivity defect. A signed determinant also needs a spectral-cut convention. Infinite-dimensional measure existence and convergence of the product over sectors are separate obligations.

At 108:32–35, the integration domain changes again: a complete winding sector becomes fields at one minimal level with a particular orbit type. Orbit-type constraints are not generally linear subspaces, and a Gaussian restricted by a nonlinear constraint does not automatically equal the determinant of the original linear operator. Zero belongs to a linear subspace but has no nontrivial periodic orbit; this elementary case already prevents the stated orbit condition from being a linear-subspace definition without qualification.

The evolution claim at 108:38–41 is also incorrect. If a mode has eigenvalue λ, the even part of exp(−tκλ) is cosh(tκλ), not exp(−tκ²λ²). For t>0 and κλ≠0, the former is at least one and the latter is less than one. `GaugeTorusSpectralChecks.even_evolution_ne_heat` checks this with actual real exponentials. On the full signed spectrum unbounded below, exp(−tκB) also need not be a bounded positive-time semigroup. Oscillatory unitary evolution would require a different factor i and a stated time convention.

## Sector Determinant Lemma: the operator changes during its proof

Lemma 6 begins at 109:18–22 with B restricted to a fixed U(1) weight n. At 109:35–110:9 it correctly recognizes that the quotient by Zₙ retains every weight m divisible by n, not one fixed weight. It then calls this entire congruence sum the original sector. The two definitions are different, so this part of the proof does not establish the lemma as stated.

There are direct witnesses. The Hopf contact form has weight zero and survives every cyclic quotient, whereas it does not belong to a nonzero weight-n sector. In particular, for L(2,1), it gives the fundamental curl eigenvalue 2, corresponding to the manuscript's index ℓ=1. Equation (65) keeps only ℓ divisible by 2 and omits it. Thus weight divisibility cannot be replaced by eigenlevel divisibility. Projection acts on weights within each representation and changes multiplicities, rather than simply discarding every nondivisible level.

`GaugeTorusSpectralChecks.cyclic_invariance_does_not_select_weight` supplies an exact circle-character witness: a nonzero constant function is invariant under the order-two subgroup but does not transform by the circle's weight-two character. The Hopf one-form and lens-spectrum specialization above remain written geometric arguments.

For the quotient metric and ordinary volume measures, pullback by an n-sheeted local isometry multiplies the squared L² norm by n. The normalized pullback n^(−1/2)q* is isometric. The manuscript's unnormalized isometry assertion at 110:3–7 needs that correction or normalized measures. Its legitimate spectral intertwining concerns the complete invariant subspace, not the original fixed-weight restriction.

### What the cited determinant source actually verifies

The available Nash–O'Connor preprint, hep-th/9212022v1, has τ₊(2,0)=τ₋(2,0)=τ(2,0)=0 as equation (4.17), not the scalar determinant formula attributed to it at 110:13–17. Its one-form calculation uses character averages and shifted residue classes; see equations (5.21)–(5.32). That is materially different from equation (65)'s single progression. The preprint also defines torsion using a weighted combination of form determinants and specifies a flat coefficient bundle and acyclicity. [Nash and O'Connor](https://arxiv.org/pdf/hep-th/9212022).

The manuscript cites the 1995 journal version. Its [arXiv record](https://arxiv.org/abs/hep-th/9212022) lists a later erratum. The publisher returned 403, so the journal's equation numbering and the erratum have not been verified. The citation mismatch above is established for the available preprint, not asserted for an unseen edition. A complete coefficient audit must identify and inspect the corrected published formula.

Equation (63)'s unspecified polynomial/logarithmic R(p) cannot be ignored when extracting a polynomial coefficient. The displayed cosine sum does have a simple exact evaluation: for p≥1 it equals (p^(−2)−1)ζ(3), by the finite roots-of-unity sum and absolute convergence of the k^(−3) series. Thus its stated −ζ(3)+O(1) estimate is compatible with a sharper remainder; it does not by itself derive a p² term. This roots-of-unity calculation is written, not yet kernel-checked.

**Transcription caution:** the image of equation (65) contains 2/p^(2s−2), which equals 2p^(2−2s). The extraction loses the fraction bar. That algebraic rescaling is correct; the error is its proposed invariant-spectrum input and the unproved derivative/asymptotic calculation. Do not report an exponent-sign error in that rescaling.

The passage from B² to a signed determinant also needs a spectral cut and zero-mode conventions. A standard upper-cut expression has a phase involving both ζB²(0) and ηB(0); dropping terms or choosing the opposite sign needs justification. Theorem 49's ratio and equation (66) use different displayed eta signs. Without matching domains and cuts, neither formula establishes the required phase comparison.

## Torsion cancellation cannot determine an individual determinant

At 111:3, the product over all nontrivial nth roots of unity does have value n before inversion. Calling its reciprocal the torsion of a lens manifold requires a specified coefficient representation and, in nonacyclic cases, homology bases or determinant-line normalization. Those are not supplied by the bare product.

The analytic-torsion combination at 111:4 is also not the general three-dimensional one. Write Dq=log det′Δq for full Hodge Laplacians. Up to the reciprocal torsion convention, Hodge duality gives (3D0−D1)/2. If D1 means only coexact one-forms, the corresponding expression is (2D0−D1,coexact)/2. Neither convention gives the printed (D1−D0)/2. The precise bundle, zero modes and boundary conditions remain essential.

Even a valid cancellation in a determinant ratio fixes only that combination. Adding the same free quadratic term to both terms leaves their difference unchanged. It cannot independently establish the separate claimed −2ζ(3)n² coefficients. The subsequent exponentiation at 111:24–27 repeats the inverse-square-root sign/factor error already checked in `GaugeSpectralReductionObstructions`.

Remark 33 lists possible odd zeta values on higher spheres but gives no matching eigenmultiplicities, character projectors, determinant or estimate establishing dominance of ζ(3). A polynomial multiplicity and a formal derivative are not a proof of the stated hierarchy for the changed operators. The stated upper bound also contradicts the examples: dimension minus two gives ζ(3) for S5 and ζ(7) for S9, while the same paragraph includes ζ(5) and ζ(9).

## Knot-complement determinant and Poincaré-duality factors

Theorem 49 and Lemma 7 require an analytic boundary-value problem. Removing a knot from the round sphere gives an incomplete manifold; removing a tubular neighborhood instead gives a compact manifold with boundary. Flat twisting does not automatically choose a self-adjoint domain, boundary conditions, a discrete spectrum or a regularized determinant. For links, specifying one meridian holonomy also leaves the other components' holonomies unstated unless an additional convention identifies them.

For p>1, a coexact p-form is not itself a vector field. A form-to-flow construction is needed before the higher-shell orbit restriction can be interpreted; metric duality alone does not produce a unique vector field.

At 112:12–23, an orbit constraint is converted into twisted boundary conditions without a construction. An arbitrary self-adjoint elliptic operator's twisted/untwisted determinant ratio is not automatically Reidemeister torsion. Analytic torsion is a specific weighted combination of determinants in a de Rham complex. Cheeger–Müller identifies correctly defined torsions under its hypotheses; it does not turn every determinant into torsion. A boundary extension requires its own conditions and possible corrections. The finite determinant-information witness from the preceding review also warns against reconstructing a complete operator or observable from one determinant value.

The S³ duality formula at 112:31–34 is false. For a connected knot K, the exact sequence of (S³,K) gives H¹(S³,K)=0, whereas H₁(S³\K)=Z. The relevant relative degree is two, not one. The next paragraph's degree-two relation is compatible with the appropriate duality, but a degree shift is not a numerical factor of one-half in a physical coupling.

Nor does calling an action L² reverse a real bosonic Gaussian determinant exponent. Both ordinary quadratic Gaussian integrals yield an inverse square root, subject to field content and conventions. The printed comparison of exponents −1/2 and +1/2 changes a sign, not their magnitude by a factor of two. The factors 1,4,2 in equation (71) therefore have no demonstrated index or Gaussian derivation. Their later arithmetic ratios in Remark 34 and Corollary 18 are conditional substitutions into supplied values. Numerical mass agreement, whose precision and provenance remain to be checked, does not prove those factors.

Remark 35's chain fails at its step identifying an arbitrary spectral determinant with analytic torsion by definition. Alexander polynomials and Reidemeister torsions are also related under specified conventions; they are not mutually exclusive candidate data. The choice of operator, complex, flat local system and boundary problem must precede any claim that a particular knot invariant is forced.

## The printed curl zeta omits a logarithmic term

For the positive spectrum and multiplicities actually printed at 114:19–26, set k=ℓ+1. On Re(s)>3,

    ζB(s) = Σ(k≥2) (k²−1)/kˢ = ζR(s−2) − ζR(s).

Both sides have the corresponding meromorphic continuation. Therefore

    −ζB′(0) = −ζR′(−2) + ζR′(0)
             = ζR(3)/(4π²) − ½ log(2π).

The manuscript omits the logarithmic term. The first equality and the nonzero logarithmic contribution are checked using actual Mathlib zeta, convergent series, complex differentiation and the existing theorem for ζR′(0). The special value ζR′(−2)=−ζR(3)/(4π²) is currently a written import from the zeta functional equation, not a new formal theorem in this module. [DLMF 25.6, derivative values](https://dlmf.nist.gov/25.6#ii).

This calculation uses the positive branch in the printed series. The absolute determinant over both signs doubles the corresponding logarithm; the signed determinant additionally needs its phase. Page 112 writes +ζB′(0) as the positive constant, while p. 114 writes −ζB′(0) as that constant. Neither displayed formula matches the supplied series. Correcting this affects the asserted coupling κ and every downstream mass formula using it.

## Framing and helicity do not supply the missing normalization

The connection selects the contact distribution ξ but does not choose an arbitrary nonzero section along a knot without further data. Under the standard transverse self-linking definition, the contact section extends over a Seifert surface. For a positive (p,q) torus knot in the standard tight contact structure, the maximal self-linking is pq−p−q, giving 1 for the trefoil, not 6. If the author means a torus framing or an arbitrary section along the knot, that is a different framing choice and must be specified. [Etnyre and Honda, Theorem 2.8](https://etnyre.math.gatech.edu/preprints/papers/knotsI.pdf); [Etnyre, §2.6.3](https://etnyre.math.gatech.edu/preprints/papers/legsur.pdf).

Equation (75) has an independent amplitude problem. Replacing a nonzero eigenform A by cA for c>0 preserves its eigenvalue and geometric orbit trajectories up to a time rescaling, but

    H[cA] = c² H[A].

Consequently orbit type, winding label and framing alone cannot fix a nonzero helicity. A norm, flux or connection normalization is an additional premise. The generic quadratic scaling obstruction is kernel-checked; its specialization to the integral is the written bilinearity calculation.

The Clifford torus has two circle factors of radius 1/√2 in the usual embedding. That fact does not force division of helicity by this radius rather than another geometric quantity. The word unique in Remark 36 needs a defined observable, dimensional requirements and an admissible class of normalizations. Likewise, an integer framing and a Chern–Simons level are distinct data; their integrality does not imply equality. No Zℓ action on the claimed framed domain is constructed to justify uniform allocation among framing units.

At 114:16 the action is printed as (1/2)∫A∧⋆dA. With A a one-form on S³, its integrand is a two-form and cannot be integrated over S³ as written. The typed Chern–Simons expression is A∧dA, equivalently A∧⋆(BA) for B=⋆d. This should be repaired before any Gaussian derivation.

Remark 37 changes the earlier single-determinant story: it now explicitly says the helicity term is a separate classical action. A classical-background factor and a fluctuation determinant can coexist in a specified stationary-phase calculation, but the background and stationarity have to be proved. A nonzero unconstrained curl eigenmode with nonzero eigenvalue is not a stationary point of the homogeneous quadratic action. Along amplitude scaling its derivative is 2H[A]; `quadratic_radial_derivative` checks the generic variation. The equality of the classical and one-loop contributions in 115:43–48 is asserted, not computed. It cannot repair a missing determinant term by declaring an equal classical contribution.

## Remaining work

Theorem 51 and pp. 116–125 have now been reviewed in mass_formula_pending_review.md; continue at p. 126. Reassess the provisional atomic decomposition and formalize its remaining mathematical obligations. The owning Rust validator now exposes explicit aggregate limits while preserving its default limits and the same structural checks. The review adapter uses bounded larger input; structural replay does not certify semantic completeness.

The exact special-function, exponential, character and quadratic checks are deliberately narrower than the full geometric and physical claims. Torus-flow construction, boundary spectra, corrected published determinant sources, knot invariants, all physical maps and the complete readable edition remain outstanding.

## Continuation corrections after pp. 116–125

Equation (90) on p. 120 restores the logarithmic term omitted earlier. This is an internal inconsistency between the displayed formulas. The exact cutoff family of (89) now has checked finite-tail derivatives and determinant ratios; it does not yield the asserted quadratic n dependence. The p. 122 muon table also contradicts the earlier PDG error-bar claim, even allowing for rounding. See the continuation review and updated claim assessments for the precise scopes.
