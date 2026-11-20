# The spectral-to-mass argument, taken apart: PDF pages 86–95

All 641 extracted fragments on these ten pages have been substantively read and all ten original page images inspected. This twenty-four-section review records surviving mathematics, failed inferences and repair costs with initial mapping now recorded in spectral_foundation_claims.json. All 641 fragments are classified: 592 substantive fragments map to 321 assessments and 49 layout fragments are separate. Theorem 41 and Remark 29 continue on p. 96 and are assessed in the continuation reviews. Table 5 is now reconstructed in table5_reconstruction.json, including content recovered outside the original page boundary; the original PDF remains unchanged.

## 1. Zeta regularization needs an operator, domain and phase convention

**Source:** p. 86, fragments `page_086_line_007`–`page_086_line_014`.

The familiar expression \(\log\det_\zeta P=-\zeta'_P(0)\) is conditional on constructing the zeta function and its continuation, removing or otherwise treating zero modes, and having the required regularity at zero. A signed first-order operator also needs a spectral cut or an explicitly defined absolute-value determinant and phase information. It is not automatically the same object as the positive Laplacian determinant in analytic torsion. The identity \(\zeta_R'(-2)=-\zeta_R(3)/(4\pi^2)\) does not alone identify either operator determinant or a particle mass. The later determinant calculation must supply that connection.

**Repair price:** state the precise operator and Hilbert domain, eigenvalue multiplicities, treatment of zero and negative eigenvalues, and normalization scale. Derive the continuation used and distinguish the full determinant from its absolute value.

## 2. Knot determinant, Reidemeister torsion and analytic torsion are not interchangeable names

**Source:** p. 86, `page_086_line_015`–`page_086_line_026`.

The expression \(|\Delta_K(-1)|\) is a particular Alexander-polynomial evaluation, conventionally called the knot determinant. A Reidemeister torsion requires a specified representation and chain-complex normalization; an “abelian representation” alone does not specify its parameter. For example, an unknot exterior retracts to a circle. A nontrivial one-dimensional character with value \(t\) yields a two-term cellular differential \(t-1\). Its acyclic torsion involves that determinant or its inverse, depending on convention, rather than an automatically prescribed constant one. Reduced normalizations must be stated explicitly if they remove this factor.

The Hopf link has two components, so the list of “three knots” already needs correction and the representation variables need attention. Cheeger–Müller compares appropriately defined combinatorial and analytic torsions under its hypotheses. It is not an equality with one arbitrary Beltrami determinant on an untreated noncompact knot complement. Boundary conditions, metrics, flat coefficient data, homology bases when needed and the relation between the relevant operators are missing here. The assertion that a zero of an Alexander polynomial requires precisely the named regularization also needs its theorem and hypotheses. The later regularization has now been assessed in mass_formula_pending_review.md: its root count fails, and its proposed abelian regularization has not been identified with the cited nonabelian invariant.

## 3. Summary promises and comparison tables are still claims

**Source:** pp. 86–89, especially the numbered results on pp. 86–87, Table 5 on p. 88 and the proof-summary table on p. 89.

The ten advertised physical outputs are obligations, not evidence for themselves. Each needs an independently reproducible derivation and a definition of the observable. The empirical meaning of the displayed quark masses, for example, will need a renormalization scheme and scale. Broad comparisons with all other approaches require a defined comparison scope and primary sources. Naming every result a theorem does not establish that no conjectural step remains.

The repeated Coleman–Mandula discussion inherits the earlier distinction between a theorem's symmetry conclusion and a supplied assumption of a trivial gauge bundle. Compact internal geometry does not alone rule out asymptotic states in an external spacetime. The construction must specify which physical spacetime and scattering theory it supplies. The later claim to recover ordinary four-dimensional physics then has to be reconciled with the proposed reason for escaping the theorem.

The assertion of a transition at winding four must be tested against the actual knot family, not inferred from a complexity analogy. In particular \(T(2,2)\) and \(T(2,4)\) have two components; changing from knot to link is not by itself a proof of chaotic dynamics or the disappearance of particle states. The later KAM and knot arguments have now been read and mapped; reduction_knot_pending_review.md records the missing dynamical hypotheses and failed dimension/rank criterion.

## 4. Circle weights exist without a nonzero Chern class

**Source:** Theorem 36 and Remark 28, p. 90, `page_090_line_019`–`page_090_line_043`.

Fourier decomposition under an actual unitary circle action is a valid mathematical route. Integer characters are a property of the circle representation itself: they also occur on a trivial product bundle with \(c_1=0\). The nonzero Chern class is not necessary for that integrality. The earlier `GaugeChargePhaseDescent` result supplies the relevant character descent condition, not the manuscript's failed charge-to-holonomy implication.

On a nontrivial bundle, a fixed-weight scalar function corresponds to a section of an associated line bundle on the base. Its local coefficients are not generally ordinary globally defined scalar functions on the base. A charge interpretation additionally needs the physical representation and charge normalization. An invariant differential operator may preserve these sectors, but a Klein–Gordon equation does not follow from that commutation statement alone.

Remark 28 refers to itself for a full distinction from compactification. More substantively, invoking a Riemannian submersion does not supply a Lorentzian dynamics or a mass observable. The p. 90 physical-unit formula is printed as \(m_k=(\hbar/c)\lambda_k\), **not** \(\hbar c\lambda_k\); the raw extraction lost the fraction bar. A criticism of the latter would be an extraction error.

## 5. The unique-operator argument repeats earlier failures

**Source:** Theorem 37, pp. 90–91, and Corollary 13, pp. 93–94.

The unit-round-three-sphere Hopf field can satisfy \(\star dR^\flat=2R^\flat\) with a compatible orientation. That valid example does not force every physical propagation operator. The Etnyre–Ghrist correspondence is sensitive to the contact form and adapted metric; it is not a universal identification of all the operators used here. The earlier counterexample to quadratic-action uniqueness and the freedom to add a scalar zeroth-order term to an equivariant first-order operator still apply. Principal-symbol uniqueness would not remove that freedom.

“Coexact” is a condition on sections involving a differential operator, not a pointwise subbundle whose fibers can simply be inserted into Schur's lemma. In addition, \(\star d\) on middle forms is formally skew-adjoint in dimensions congruent to one modulo four; the self-adjoint convention there uses \(i\star d\). Thus the asserted unchanged self-adjoint real operator on \(S^5\) and \(S^9\) is not repaired merely by adjusting its scale. These distinctions are explicit in [Bär, *The curl operator on odd-dimensional manifolds*, Lemma 2.1 and Definition 2.2](https://arxiv.org/pdf/1702.02044).

## 6. The printed Beltrami–Dirac spectral shift fails

**Source:** Theorem 38, pp. 91–92, `page_091_line_029`–`page_092_line_016`.

The statement uses integer \(k\ge0\), while the proof replaces it by half-integer \(j\ge0\) without changing the displayed spacing. On the unit round three-sphere, the nonzero coexact curl eigenvalues are \(\pm(k+2)\), with multiplicity \((k+1)(k+3)\), whereas the spin Dirac eigenvalues are \(\pm(k+3/2)\). See [Bär, Theorem 5.2 and Remark 5.3](https://arxiv.org/pdf/1702.02044). The Dirac multiplicities are \((k+1)(k+2)\); the general sphere formula is also stated in [Boldt and Lauret, *An explicit formula for the Dirac multiplicities on lens spaces*](https://publications.mfo.de/bitstream/handle/mfo/188/OWP2014_19.pdf?isAllowed=y&sequence=1).

The lowest positive values are therefore two and three-halves, with multiplicities three and two. The claimed global shift by positive one-half is wrong. Even the manuscript's own negative branches do not obey it: \(-(k+1)+1/2\ne-(k+3/2)\). Correcting an eigenvalue list cannot identify eigenspaces with different dimensions. Commuting with the same symmetry group only makes both operators equivariant; it does not make their representation content identical.

**Repair price:** use correct spectra and multiplicities, identify the two section modules, and construct any proposed intertwining or projection map with its domain, kernel and image. No such map is proved by subtracting two numbers. No Lean theorem for these differential-operator spectra is claimed here.

## 7. A half-integer left label is not an intrinsic spinor module

**Source:** Theorem 39, p. 93, `page_093_line_006`–`page_093_line_032`.

There is a valid observation to preserve: half-integer irreducibles occur in the left regular representation of \(SU(2)\). But the displayed left-times-right Peter–Weyl decomposition has an extra multiplicity: the joint decomposition uses \(V_j\otimes V_j^*\) once; multiplicity \(\dim V_j\) pertains to forgetting one of the two actions. Trivializing the cotangent bundle describes all one-forms, not just the coexact ones. The exact and coexact summands must be separated before reading off curl modes.

There is also a direct geometric obstruction to identifying ordinary forms with spinors equivariantly. Write the usual action on the three-sphere as \((g_L,g_R):x\mapsto g_Lxg_R^{-1}\). The central pair \((-1,-1)\) acts identically on the base and hence on ordinary differential forms. On spinors the same kernel element of the spin cover acts by minus the identity. If an equivariant linear map \(T\) connected these representations, then

\[
T(v)=T((-1,-1)\cdot v)=(-1,-1)\cdot T(v)=-T(v),
\]

so \(T=0\) over the real or complex numbers. The center action, not the word “spin” in a representation label, decides this obstruction. Equivalently, under the diagonal spatial rotation subgroup the central signs of the two equal-parity factors multiply to plus one. This does not deny half-integer labels for one left factor. It explains why that fact alone cannot supply the physical spinor transformation law, a Clifford action or fermionic statistics. The geometric identification of these kernel actions remains written. GaugeSpectralFoundationChecks now checks the conditional zero-intertwiner theorem for actual Mathlib representations and the central matrix action; it does not construct the geometric spin representations.

## 8. The variational equation and the mass-squared identification change the problem

**Source:** Theorem 40 and Figure 10, p. 94; Theorem 41(iii), p. 95.

For a symmetric operator \(B\), an unconstrained quadratic \(S[A]=\langle A,BA\rangle\) has first variation \(2\langle h,BA\rangle\). Stationarity gives \(BA=0\). The eigenvalue equation \(BA=\lambda A\) instead needs a norm constraint and its Lagrange multiplier, or another specified dynamical equation. The displayed proof supplies neither. It also replaces the earlier full interacting action by a purely quadratic one without proving that reduction.

The identity \(\Delta_{S^{2n+1}}=\Delta_{\mathbb{CP}^n}+k^2\) omits the associated-bundle connection and metric normalization. In a nontrivial circle bundle, the horizontal operator in weight \(k\) is a covariant operator on the associated bundle. The base is Riemannian and has real dimension \(2n\); a four-dimensional Lorentzian equation is not obtained for every shell just by writing a wave operator.

The manuscript alternates between first-order eigenvalues as masses and the same eigenvalues as mass squares. If the positive second-order operator is \(B^2\), its eigenvalues are \(\lambda^2\), not \(\lambda\). Moreover a signed curl spectrum contains negative eigenvalues. Assigning every one of them to a positive mass square would require a sign selection or a different operator. All of these choices affect the claimed mass formula.

Figure 10 also infers horizontality from \(\delta A=0\). On the standard three-sphere, the contact form dual to the Hopf Killing field is coclosed, but evaluates to one on the Reeb field and is therefore not horizontal. Coclosedness and horizontality are different conditions.

## 9. A winding sector is not the full spectrum of a lens quotient

**Source:** Figure 10, p. 94, `page_094_line_027`–`page_094_line_029`; Remark 29, p. 95, `page_095_line_048`–`page_095_line_052`.

A fixed circle weight \(n\) and invariance under its finite cyclic subgroup are different requirements. Functions or forms descending to a quotient by \(\mathbb Z_n\) can include every circle weight divisible by \(n\), not just weight \(n\). In particular weight zero descends. For functions, the constant function descends to every such quotient but is not a nonzero weight-\(n\) character. For ordinary forms, the standard contact form is circle invariant and descends as well. Any sector-to-quotient spectral equality therefore needs an additional projection and a proof that it is the one used in the cited determinant formula.

**Repair price:** distinguish the isotypic component from the invariant sum of components, then recalculate the relevant restricted spectral multiplicities. A theorem for a whole lens quotient does not automatically evaluate a single winding sector.

## 10. A determinant value does not recover all its eigenvalues

**Source:** Theorem 41(iv), p. 95, `page_095_line_010`–`page_095_line_013`.

Consider the positive matrices

\[
A=\operatorname{diag}(1,4),\qquad C=\operatorname{diag}(2,2).
\]

Both have determinant four, but their traces are five and four. The first has an eigenvector with eigenvalue one; the second has no nonzero such eigenvector. Their shifted determinants differ:

\[
\det(A-tI)=(1-t)(4-t),\qquad
\det(C-tI)=(2-t)^2.
\]

All five statements—positive definiteness, equal determinants, unequal traces, the two parameter-dependent formulas and the eigenvalue-one distinction—are checked using actual Mathlib matrices in `GaugeSpectralDeterminantObstruction.lean`. The receipt records the source and printed axioms. No floating-point approximation is used.

This is a finite obstruction to the **general inference** from one determinant value to a complete spectrum, not a model of the proposed differential operator. A determinant as a function of an added spectral parameter can carry more information; the two polynomials show precisely the distinction. To recover masses from a single determinant, the manuscript would need additional restrictions and an injectivity or reconstruction theorem for its actual operator family.

## 11. Gaussian and resolvent formulas require further data

**Source:** Theorem 41(i)–(v), pp. 94–95.

For a real positive quadratic action written as \(S[A]=\langle A,BA\rangle\), the normalized Gaussian covariance is \((2B)^{-1}\). The familiar covariance \(B^{-1}\) uses the half-normalized action. An indefinite first-order curl operator does not give a convergent real Euclidean Gaussian integral without a contour or another prescription. Fermionic and gauge integrals also have different determinant and constraint factors. The full previously displayed interacting theory is not made Gaussian by naming its quadratic part.

It is a parameterized resolvent \((B-zI)^{-1}\) that has poles at spectral values of \(z\). A single inverse \(B^{-1}\) is not such a meromorphic family; zero modes must be treated before it even exists. The manuscript must define the variable and Green's-function convention before using pole language to identify masses.

Finally, an asymptotic \(O(1)\) remainder in a logarithmic determinant cannot yield exact masses at winding one, two and three without a proved value or bound for that remainder. An exponentiated unknown term is an unknown multiplicative factor. The pp. 96–97 continuation now has a separate review, including its determinant-exponent error. The later coefficient derivations have now been inspected in torus_determinant_pending_review.md and mass_formula_pending_review.md. They expose additional domain, framing, cutoff and numerical-agreement problems; the corrected journal determinant formula remains unverified.

## 12. The Reeb correspondence pays for an adapted metric

**Source:** Theorem 37, p. 91:5–15.

For a specified contact form, the Reeb field is uniquely determined by its two defining equations. That is uniqueness relative to that form. A contact form on a circle bundle need not have the circle generator as its Reeb field without the required invariance, normalization and curvature conditions.

The [Etnyre–Ghrist correspondence, Theorem 2.1](https://etnyre.math.gatech.edu/preprints/papers/hydro.pdf) relates nonsingular rotational Beltrami fields and Reeblike fields, with a suitable metric in the converse. That metric choice cannot be suppressed when the next step claims a fixed spectrum, a unique Hessian and particle masses.

**Repair price:** specify the contact form, metric, orientation and musical identification, and prove that they match the action's field space. The normalized round-three-sphere eigenvalue two is a valid example, not a uniqueness theorem for all higher-shell dynamics.

## 13. Shared symmetry does not identify operators or eigenspaces

**Source:** pp. 91:34–42 and 92:3–16.

Commuting with a group action preserves isotypic components, but an equivariant operator can still act on their multiplicity spaces. Even adding a real scalar multiple of the identity preserves equivariance and the principal symbol of a self-adjoint first-order operator while changing its spectrum.

The new Lean module checks a sharper obstruction with actual Mathlib representations: if one group element acts as identity on the source and minus identity on the target, every intertwiner is zero. It also checks \((-I)X(-I)=X\). Applying the result to §7 still requires the written identification of the Spin(4) kernel actions. Lean has not constructed those geometric representations here.

**Repair price:** exhibit the section spaces and map, including equivariance and its operator relation. Unequal round-sphere multiplicities already exclude the advertised level-by-level isomorphism. A symmetry-breaking projection would be a different construction.

## 14. A Dirac operator, a spinor and fermionic statistics are separate structures

**Source:** p. 90:3–4; pp. 92:13–31 and 93:25–32.

The source moves from a half-integer representation label to a Dirac operator and then to fermionic modes. A Dirac construction requires a Clifford module and compatible connection. A quantized fermionic field additionally needs a statistics prescription and physical dynamics. Neither a Fourier label nor a spectral shift supplies these.

The claim that the Dirac framework cannot calculate a mass determinant is too broad. A suitable operator and domain can admit a zeta determinant; the name Dirac does not prevent that construction. The missing step is an identification with the proposed Beltrami determinant.

**Repair price:** construct the representation, differential operator and quantum field separately, then prove their connections. An added spin structure or statistics rule is an explicit input.

## 15. Yukawa terms are not the general bridge between gauge fields and fermions

**Source:** p. 92:38–44.

The source describes gauge fields and spinors as two independent field types joined by a Yukawa bridge. A charged spinor already couples to a connection through its covariant derivative; a Yukawa term couples fermions and a scalar. The manuscript's own equation (19), p. 60, separates gauge currents from Higgs–fermion terms.

Calling one connection universal does not produce the scalar and spinor components with correct transformation laws, kinetic terms and statistics. This comparison cannot establish that the proposed model reproduces the Standard Model.

**Repair price:** derive the actual component terms and coefficients. The component-action audit on pp. 56–85 remains necessary.

## 16. Spectral stability does not compute a mass shift

**Source:** p. 92:32–37; p. 90:6–18.

A perturbation theorem does not determine the torsion perturbation, its matrix elements or resulting eigenvalues. Preserving self-adjointness is different from computing a mass. A degenerate eigenspace requires its perturbation matrix.

Likewise an internal spectral gap does not by itself establish spontaneous symmetry breaking. A vacuum, symmetry action, energy or effective potential and order parameter must be supplied. The Fermi-scale identification is an empirical normalization whose units and radius convention must remain explicit.

**Repair price:** construct the operator family, verify the analytic hypotheses, calculate the shifts and define the observable. Separate an inserted scale from derived dimensionless ratios.

## 17. Table 5 is recovered; its comparisons and references remain claims

**Source:** p. 88:2–208; table5_reconstruction.json.

The table has ten feature rows and eight framework columns: eighty comparison cells. The original rotated page shows rows one through eight, clips part of row nine and excludes row ten and the caption. Enlarging the MediaBox of an in-memory copy recovers the existing content without changing the source PDF. Some extracted lines merge neighboring cells; the reconstruction records shared anchors and normalized readings.

Four TUFT references point to different subjects:

| Table claim | Printed reference | Actual named statement |
| --- | --- | --- |
| Four-dimensional general relativity | Theorem 6 | Charge-to-holonomy, p. 22 |
| All constants are topological | Theorem 8 | Trivial bundles and intertwined groups, p. 24 |
| Singularities are eliminated | Theorem 7 | Universality and representability, p. 23 |
| A unique vacuum | Theorem 5 | Interaction field strength, p. 20 |

Correcting these references would improve navigation, not supply proofs. Other-framework comparisons need a defined scope and primary evidence. “Planck-scale only” is a universal exclusion claim, not established by this table. The Standard Model column changes its comparison object when it says gravity is absent but later discusses singularities in GR. Preserve the caption's qualification that the approach is *claiming* a parameter-free pipeline.

**Repair price:** fix the layout and references, define the criteria and support each comparison. The eighty reconstructed cells now link individually to provisional claim-ledger entries; initial coverage does not establish their validity.

## 18. The ten-row roadmap needs dependencies as well as numbers

**Source:** p. 89:21–47.

The circle, spin and mass rows inherit the gaps above. The knot-assignment, KAM and helicity rows have now had their later proofs read and mapped. The reduction, torus and mass-formula continuation reviews record the failed minimality, dynamical and framing arguments; they are no longer unread future obligations.

The determinant-exponent row cites Lemma 7, the knot-complement statement on p. 111. Sector asymptotics is the named Lemma 6 on p. 109. The constants row includes Theorem 20, canonical unification on p. 39, without an identified elementary-charge derivation. Duplicate and rejected heading candidates must not be treated as alternate theorems.

Mixing, constants and dark-energy claims have separate continuation reviews. A one-loop calculation needs an exactness theorem for the actual model before it establishes a nonperturbative result.

**Repair price:** connect every output to its precise hypotheses and proof. Distinguish a reference correction, a mathematical repair and a physical identification.

## 19. Figure 10 contains seven consequential inference arrows

**Source:** p. 94:21–58.

The figure has five main-chain boxes and three generation-output boxes: eight boxes, seven arrows.

| Transition | Required construction |
| --- | --- |
| Field equation to winding sectors | Typed equation, invariant domain and decomposition of the actual action |
| Sector to lens determinant | Projector onto the intended weight rather than all cyclic invariants |
| Determinant to Gaussian and propagator | Integration prescription, gauge factors, normalization and parameterized resolvent |
| Gaussian to mass expression | Observable map, correct determinant exponent and remainder control |
| Expression to each generation output | Assignment, species factors, units and comparison conventions |

The last row represents three arrows. Fourier orthogonality may diagonalize a quadratic form, but interacting products can have total weight zero and survive integration. It does not remove the earlier action's interactions.

The first box also crosses among frame-valued torsion, a contact three-form and shell-dependent coexact degrees. Its coclosed-to-horizontal inference fails by §8's contact-form example.

**Repair price:** prove each transition on a consistent field space. The diagram is an obligation map, not its proof.

## 20. A fixed circle weight does not determine an SU(2) dimension

**Source:** p. 94:36 and p. 95:27.

The dimension \(n+1\) belongs to an SU(2) irreducible with a specified highest weight. A fixed weight under a circle subgroup does not select that irreducible without a restriction and minimality argument.

For \(n\ge0\), the functions
\[
f_j(z_1,z_2)=z_1^n|z_1|^{2j},\qquad j=0,1,2,\ldots
\]
on the unit three-sphere all have weight \(n\) under simultaneous circle multiplication. They are linearly independent: restricting a finite relation to real \(0<z_1<1\) produces a polynomial vanishing on an interval. Thus a fixed-weight function space is not automatically one finite-dimensional representation. This written witness is about functions, not a complete coexact-form calculation.

**Repair price:** identify the operator eigenspace, irreducible and weight projector together. Prove the required minimality and multiplicity before inserting the factor into a mass formula.

## 21. The five coefficient rows import more than a measured scale

**Source:** p. 95:23–40; Figure 10.

The rows give \(\Lambda=\sqrt{2\pi}v\kappa^6\), \(n+1\), \(a=\kappa\gamma_{\rm eff}\ell\) with \(\ell=6\), \(\zeta(3)n^2\), and a knot-complement factor \(\phi_n\). The square root covers only \(2\pi\).

Calling these quantities geometric does not prove they are uniquely fixed. Action normalization, metric scale, effective coupling, framing, selected mode and boundary problem all need definitions. The later review distinguishes torus framing from contact self-linking; six cannot be transferred between them without an identification. It also distinguishes a removed knot from a compact exterior with boundary.

**Repair price:** give each coefficient its definition, source, invariance statement and reproducible calculation. Explain which choices remain and how they change the observables. Counting empirical inputs is not a proof that every other choice is forced.

## 22. The cited torsion calculation uses a different operator and measure

**Source:** p. 86:21–26; p. 94:27–31; p. 95:41–57.

The available [Nash–O'Connor preprint](https://arxiv.org/pdf/hep-th/9212022) studies Laplacians on forms with specified coefficient data and combines determinants into torsion. Section 2 states its torsion convention and includes gauge-fixing factors in the oscillatory quadratic calculation. These must be matched before transferring coefficients.

A result for that lens-space problem does not evaluate a single circle-weight curl determinant. Cancellation among several determinants does not determine each separately. The earlier torus review inspected further equations and records the unresolved publication-version issue: the corrected journal formula and erratum have not been verified. This pass checked the setup, not all forty-nine pages anew.

**Repair price:** identify the edition, theorem, operator, twisting, domain, zero modes and phase. Derive the relation to the restricted curl operator while retaining every gauge and normalization factor.

## 23. A prediction needs an observable and an error statement

**Source:** pp. 86:28–44, 87:3–33 and 94:41–58.

The advertised masses, mixing, anomalous moment, constants, dark energy and interferometric phase are distinct observables. Quark masses require a scheme and scale. A phase needs an experiment and reference; a global phase is not automatically observable. Hierarchy and generation predictions require the unproved assignment of modes to particles.

Listing masses does not derive them or compare their uncertainties. The later mass review already found an inconsistency between the source's muon-agreement claim and its own uncertainty. The existing checked evidence is reused.

A falsification criterion must fix assumptions, bound approximation errors and specify conflicting measurements. An unspecified \(O(1)\) determinant remainder cannot establish exact small-winding values.

**Repair price:** publish inputs, observable maps, error bounds and comparison conventions. Separate an incorrect prediction from an unproved derivation of a number.

## 24. Put back together: the valid core and missing construction

A useful mathematical core survives: studying circle-equivariant operators on specified Hopf geometries. Once metric, field space and domain are fixed, Fourier analysis, spectral theory and suitably defined determinants are legitimate tools. The normalized Reeb example and conditional character integrality also survive. These do not alone supply Standard Model fields, Lorentzian dynamics or a mass observable.

Reconstruction requires four connected constructions: a typed action with its actual Hessian; correct section representations and projectors; a defined measure and regularized quantity; and an observable map. A repaired formula or extra convention changes the model unless equivalence is proved.

Ten new declarations in GaugeSpectralFoundationChecks check the conditional representation obstruction, central matrix action, signed spectral arithmetic, unequal supplied multiplicities, squared eigenvalues, negative mass-square exclusion and an actual Mathlib Gaussian variance. They do not formalize the differential-operator spectra, spin geometry, path integral or physics. Existing determinant, charge-descent, reduction and torus results are reused.

The author can answer precise challenges: which domain and measure define the determinant; which projector selects one winding from a lens quotient; which equivariant map overcomes the center-action mismatch; which constraint produces the eigenvalue equation; which calculation turns determinant normalization into mass; and which estimates justify exact values at windings one, two and three? These are concrete opportunities to repair or correct the review.

## Initial mapping checkpoint and remaining obligations

All 641 fragments are now initially classified. spectral_foundation_claims.json and its Markdown companion contain 321 provisional assessments, including all eighty Table 5 cells, eight Figure 10 boxes and seven arrows, ten roadmap rows and five coefficient rows. Eleven local named statements are decomposed while retaining the earlier Theorem 41 and Remark 29 continuation assessments. The p.95 Lemma 6 table-cell candidate remains rejected.

The source graph now records 125 new statement decompositions and 175 relationships: 48 explicit named references, 119 asserted source inferences, seven figure arrows and one source-sentence continuation. A reference edge does not certify support; a source arrow does not certify inference validity. The duplicated Axiom 1 label and mismatched theorem references retain explicit warnings.

Initial fragment coverage now spans all 247 pages. Final semantic atomic completeness, corrected-source transcription, remaining analytic/physical specializations and the assembled reader review remain open. The next audit must challenge whether each mapped assessment is sufficiently atomic, every asserted dependency is accurately typed, and each claimed repair actually supplies its missing premises.
