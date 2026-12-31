# Five-sphere action and quark masses: PDF pp. 126–135

All ten pages were read as extracted text and inspected as page images. The long boxed quark formula on p. 131 extends beyond the right text block and page boundary; its recovered expression is recorded separately, but the complete visible rightmost layout is not verified. The p. 131 numerical table and p. 134 shell comparison table are readable. The companion ledger contains 118 provisional atomic assessments, mapping all 486 substantive fragments and classifying 22 header, page-number and margin-number fragments separately. Atomic completeness remains subject to final review. The original source is preserved. Neutrino claims begin on p. 135 and continue beyond this review.

## 1. The printed quadratic five-dimensional action is a boundary term

**P1, p. 126 lines 27–45; p. 132 lines 25–35 and 43–48.** The original norm action for a two-form is replaced by the functional integral of C∧dC without an equivalence argument. For an ordinary globally defined smooth two-form C,

    d(C∧C) = dC∧C + C∧dC = 2 C∧dC.

The second equality has a plus sign because the degrees are three and two. Stokes' theorem on the closed five-sphere therefore gives integral C∧dC = 0 for every such C. Restricting to coexact forms does not change this. Its first variation and Hessian are zero. The asserted nonzero helicity 8π³ nℓ in (122) cannot be the integral of this expression. The contact volume η∧(dη)² is a different form and does not supply that value for C∧dC.

This obstruction also applies to a bilinear complex action with the same displayed formula and to a sum using a symmetric internal pairing. It does not rule out a theory using a Hermitian pairing, independent fields with an antisymmetric internal pairing, local gauge potentials requiring extra patch data, or a second-order positive action. Those alternatives change the printed action and its determinant problem. A connection-based five-dimensional Chern–Simons action for a one-form also has different degree and interaction structure.

**Repair cost:** choose a nontrivial action and state its field type, global/local data, pairing and reality conditions. Recompute its variation, physical degrees of freedom and mass observable. Substituting the contact volume into a vanishing quadratic functional is not a repair.

## 2. The curl sign, Laplacian and multiplicities are mixed

**P1, p. 127 lines 3–15 and p. 133 lines 3–8.** On real middle-degree forms in dimension five, ⋆d is formally skew-adjoint. On coexact two-forms its square is minus the Hodge Laplacian, not the Hodge Laplacian plus four. Thus the real nonzero eigenvalues claimed for that operator are incompatible with the adjoint identity. A self-adjoint complex curl can instead be defined as i⋆d. For the unit five-sphere it has eigenvalues ±j, j≥3, with multiplicity (j²−1)(j²−4)/4 per sign. The multiplicity printed in (107), twice this number, is the combined multiplicity of both signs and can be used for the absolute operator. These statements follow from [Bär, Lemma 2.1 and Theorem 5.2](https://arxiv.org/pdf/1702.02044), whose convention explicitly inserts i in dimensions congruent to one modulo four.

In the source's indexing k≥1, the middle-degree coexact Hodge eigenvalue is (k+2)². The source instead uses the scalar expression k(k+4) and adds a curvature term by hand. Choosing i⋆d or its absolute value can recover some printed spectral numbers, but it changes the operator and cannot restore the zero Hessian of the action as written.

The zeta function in (108)/(124), considered as a supplied analytic expression, also has a missing term. Its derivative is

    ½[ζ′(−4) − 5ζ′(−2)] + 2ζ′(0)
      = ½[ζ′(−4) − 5ζ′(−2)] − log(2π).

Equations (109), (125) and (126) omit that logarithm when identifying a determinant contribution. A deliberate subtraction could define a normalized quantity, but would require a stated normalization and its effect on the mass scale. No such subtraction follows from the full printed zeta expression alone.

**Repair cost:** specify the real or complex field, operator, sign branch, spectral cut and measure. Use the corresponding spectrum consistently and retain or explicitly normalize the complete derivative. The formal work separates the actual zeta-function identity from the geometric spectrum imported above.

## 3. The helicity coefficient contains an algebraic contradiction

**P1, p. 133 lines 20–40 and p. 135 line 45.** The three supplied factors in the displayed multiplication give

    [exp(spectral5/6)/(8π³)] [8π³√3] 6
      = 6√3 exp(spectral5/6).

The next line claims this equals √3 exp(spectral5/6)[2+ζ(3)/(4π²)]. It does not. Equality would require ζ(3)=16π². A direct comparison of the positive Dirichlet series gives ζ(3)≤ζ(2)=π²/6, so the equality is impossible. This is not a precision issue or a choice of sign.

The explanation on pp. 133–134 introduces a new residual helicity normalization after the three factors have already been specified. It neither changes their definitions nor supplies an identity that makes the displayed cancellation valid. Equations (111), (128), (129) and the mass formula therefore cannot all follow from the stated product definition. The later uniqueness proof repeats the same false equality.

**Repair cost:** choose which formula is intended and explicitly change its assumptions. If the product definition is retained, the coefficient is near three times the printed value and every mass using exp(a5 n) must be recomputed. An added normalization is an additional input until independently derived.

## 4. The higher-dimensional torus, framing and orbit argument need new data

**P1, pp. 126, 132, 134 and 135.** The set in p. 132 line 16 has three independent phase coordinates. It is a three-torus in S5, not a two-torus. Its quotient by the diagonal Hopf circle can be a two-torus in CP2; quotient and preimage must be distinguished. Fixing the three coordinate moduli gives a standard Clifford torus, but neither a preferred two-direction slope nor the required field trajectory follows from that set definition.

A two-form on a five-manifold is not canonically a vector field. The ordinary three-dimensional identification of a one-form with its metric-dual flow does not generalize to these fields. Consequently, references to periodic Beltrami eigenfield orbits require an additional construction. Likewise, a horizontal four-plane distribution does not by itself select a unique normal push-off direction for a knot. Retaining a framing from a chosen three-dimensional submanifold is extra structure; it is not an intrinsic consequence of the ambient shell alone.

The full SU(3) action on S5 is transitive. Hence a nonempty proper torus cannot be SU(3)-invariant, contrary to p. 135 lines 31–33. The transitive-action obstruction is distinct from the choice of an invariant torus under a smaller subgroup. The same earlier gaps in the generation cutoff, level-equals-framing assertion and field-amplitude normalization recur here.

Merely including a three-dimensional knot into S5 does not preserve its knot-exterior fundamental group as the group of the ambient complement. A loop in S5 minus a smooth one-dimensional link can be filled and perturbed away from the link because the filling disk and link dimensions add to less than five. Importing three-dimensional knot torsion into a five-dimensional operator therefore needs a specified retained submanifold, defect, boundary or restriction construction.

**Repair cost:** distinguish the three-torus from its quotient, define the field-to-flow map, specify the framing and retained three-dimensional data, and construct the operator restriction. None is supplied by changing a dimension label.

## 5. Horizontal index counts do not force a mass doublet

**P1, pp. 128–129 and p. 131 lines 29–37.** The pointwise decomposition into a horizontal two-form part and a mixed fiber-horizontal part has dimensions six and four. Those are dimensions of fibers, not of the infinite-dimensional spaces of sections. They are not automatically irreducible Hopf U(1) weight sectors, and projection to those parts need not preserve a global coexact constraint.

The connected Hopf circle action does not reverse the orientation of its own fibers. A fiber-reversal operation is extra data. Schur's lemma does not force distinct eigenvalues on inequivalent summands: the identity commutes with every representation and has equal eigenvalues everywhere. One-forms on S3 also have a horizontal-plus-vertical decomposition, of dimensions two and one, contradicting the stated absence of an index split there.

The claimed vanishing of the leading torsion contraction with horizontal two-forms is not true merely from its index structure. At a point choose η=e5 and dη=e1∧e2+e3∧e4. Contracting the two horizontal directions e1,e2 into η∧dη gives a nonzero multiple of e5. If another Clifford operation is intended, it must be defined and calculated. Integrating the three-form α∧dα over a one-dimensional fiber or unspecified five-dimensional domain is also not a defined ordinary form integral; an actual three-cycle must be supplied.

The factor two for contraction orientations and the correction centered at n=5/2 are asserted, not computed. Winding does not establish why only the first generation is unresolved. The count ratio 4/6=2/3 is arithmetically correct, but a normalized component fraction would instead be 4/(4+6)=2/5; neither ratio determines a physical superposition without a measure and state. An invariant horizontal form such as dη already illustrates that invariance does not impose mixed-sector weight proportional to dimension. Equation (116) has 2/(3√3), as the image confirms, and must not be read as 2√3/3.

**Repair cost:** supply the actual representation, invariant operator, coexact domains, contraction and normalized states. Then solve the eigenvalue problem. The count of possible index types cannot replace that calculation.

## 6. The Hopf-link torsion derivation is arithmetically and topologically unsupported

**P1, p. 130 lines 21–38 and p. 131 lines 3–8.** The unknot exterior is a solid torus with fundamental group Z, so calling its topology trivial does not justify torsion one. Evaluating the trefoil Alexander polynomial at −1 gives three, but Alexander values and Reidemeister torsion have convention-dependent factors. Representation, basis and acyclicity data are essential. The earlier lepton calculation used a different holonomy and a different proposed regularization, so these values cannot be transferred silently.

For the Hopf link, the rational expression printed on p. 130 is not its usual multivariable Alexander polynomial. The two-coloured Hopf polynomial is one up to units; see [Cimasoni et al., Example 4.5(i)](https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/extended-signatures-and-link-concordance/A9CB9210D621B10A7F4B5251DEEDDF0C). Worse, at s=t=−1 its displayed value is 0/4. That is zero with a nonzero denominator, not an indeterminate value. There is no singularity there requiring the proposed regularization.

A direct cellular check gives a concrete comparison. The Hopf-link exterior retracts onto a two-torus. For the one-dimensional character sending each meridian to −1, the standard cellular boundary maps can be taken as

    R --d2--> R² --d1--> R,
    d2(x)=(2x,−2x),     d1(x,y)=−2x−2y.

This complex is acyclic. With the displayed cell bases, choosing d2(1) and e1 in the middle degree gives determinant two and a degree-zero boundary basis −2. Their torsion ratio is −1, hence absolute value one, not four. This is an explicit chosen-coefficient calculation; it does not certify every possible nonabelian torsion convention. For the central SU(2) holonomy −I, the standard representation splits into two such characters, whereas its adjoint action is trivial and needs nonacyclic treatment. The representation must be named.

The cited [Turaev article, §0.1 and §1.1](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/turaev1.pdf) defines torsion through based cellular complexes and explains the normalization factors relating it to Alexander invariants. Those definitions support the need to specify and compute the complex; they do not justify multiplying one number per link component without that calculation. The article was consulted at these sections only, not exhaustively searched for every possible specialization.

**Repair cost:** replace the rational expression and false indeterminacy statement, fix the coefficient representation and cell/homology bases, and calculate the actual invariant used by the five-dimensional determinant. Any different invariant yielding four must be defined and related to the physical operator.

## 7. The reported quark agreement uses incompatible comparison data

**P1, p. 131 lines 38–48.** The [2024 PDG quark summary](https://pdg.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf) specifies light-quark MS masses at 2 GeV, charm/bottom MS masses at their own scales, and a top mass extracted from event kinematics. The quoted errors for the first five are 90-percent intervals, not a common one-standard-deviation convention. Its bottom value is 4183±7 MeV; the paper's 4172.22 MeV prediction is outside that reported interval, even allowing for rounding to 0.01 MeV. The source instead compares against 4180±30. Several other rows also use different values or uncertainties. The top comparison is close enough to a rounded boundary that more precision matters.

The more fundamental omission is the map from the proposed geometric scalar to each renormalization scheme and scale. A single unlabeled mass number cannot be compared indiscriminately to those different quantities. The displayed predictions themselves still need an independent replay of the boxed formulas. The earlier appendix's fixed strings are not a substitute.

**Repair cost:** identify the physical observable and matching prescription, state the actual data edition and confidence convention, recompute the predictions and publish unrounded outputs. Remove the claim that every row agrees with the cited error interval.

## 8. Remaining supplied choices and continuation

The rules distributing six framing units over form degree, the Clifford-volume factor, the coefficients C5 and β5, and the factor σ5=σ3/4 are not derived by the stated arguments. The shell zeta is not an n-sector zeta, so it does not determine the displayed polynomial dependence on winding. Reusing the SU(2) multiplicity n+1 for S5 requires an explicit representation restriction. The scalar determinant-to-particle-mass gap and the sign change between determinant and Gaussian exponent recur. The table of four shells on p. 134 imports later framing numbers and phase orders that have not yet been reviewed.

Theorem 56 repeats the earlier false uniqueness reasoning and the false product cancellation. Its clause defining a5 as a coefficient of the log determinant also needs reconciliation with the earlier separation into classical helicity and determinant contributions. The S9 section begins on p. 135; none of its ensuing three structural claims is accepted by this review.

The module GaugeFiveSphereObstructions has 20 successfully checked declarations; five_sphere_lean_receipt.json binds their source, command and actual axiom output. Only propext, Classical.choice and Quot.sound occur. The proofs use actual Mathlib exterior powers and zeta functions, together with an explicit finite cellular complex. Full manifold Stokes, global spectral-domain construction, knot-exterior topology, and physical mass matching remain explicit imports or open obligations, even where the algebraic or analytic obstruction has been kernel checked.

The source-argument graph now records the return path Theorem 55 → Theorem 45 → Theorem 56 → Theorem 55. The last edge is explicitly marked as an inferred supporting-derivation link: section 8.18 calculates the coefficient used in Theorem 55, rather than being named as a citation there. The mass reference in Theorem 45 may be a nonessential comparison. This finding therefore requires clarification of premise roles, not an assertion that every possible proof must be circular. All ten internal links of the expanded six-statement component are preserved in source_dependency_graph.json and source_dependency_cycles.json; the condensed view is a separate representation.
