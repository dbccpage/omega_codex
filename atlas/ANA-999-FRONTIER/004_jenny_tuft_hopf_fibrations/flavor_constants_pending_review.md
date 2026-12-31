# Magnetic moments, flavor mixing and constants: PDF pp. 146–155

This continuation records a full text read and visual inspection of these ten pages. The accompanying flavor_constants_claims.json and readable ledger contain 174 provisional assessments, mapping all 454 substantive fragments and separately classifying 25 layout fragments. Exact assignments do not prove semantic atomic completeness. Stable anchors below refer to `source_units.jsonl`; the original PDF and raw Markdown extraction remain unchanged. Theorem 66 and Lemma 9 continue beyond this range, so their complete later arguments remain open. Numerical claims are distinguished from independently replayed calculations.

The principal new obstruction is Theorem 61: the displayed two quark mass matrices admit a common phase removal. Their generation-dependent real diagonal entries cannot generate the claimed CP violation. The formal module `GaugeFlavorPhaseObstructions.lean` uses Mathlib's real spectral theorem to establish actual diagonalizers, not a hypothetical diagonalization. Its receipt binds the checked source and axiom output; this is not certification of the manuscript's differential geometry or physical assignments.

## 1. Magnetic-moment continuation

**Anchors: page_146_line_003–051.** The assertion that a heavier lepton follows a helix whose extra holonomy depends on `L = log(m/m_e)` needs an actual curve, connection and holonomy calculation. Neither an area proportional to `L²` nor a back-reaction subtraction `2L` follows from naming a helix. The dressing coefficients in (153), (155) and (156) likewise need an operator or variational derivation. A determinant logarithm is not a probability fraction, so `1 − sigma_3` is not automatically a complementary projection.

There is a direct normalization error at line 010: with the previously supplied `N_3 = 4 pi²` and framing `ell = 6`,

\[
N_3/(8\ell)=\pi^2/12\ne\pi/12.
\]

Both equalities are checked in `contact_normalization` and `contact_normalization_ne_printed`. Repairing that factor changes the prediction; it cannot be silently absorbed while retaining the numerical table. The stated `zeta_B(0)=1/2` is conditionally correct for the positive S3 curl branch with zeta function `zeta_R(s−2)−zeta_R(s)`. It is not automatically the value for every absolute, signed or winding-restricted operator used elsewhere. Specify the branch and domain before combining that count with the asserted torsion exponent `4 sigma_3`.

Equation (157) divides only the universal phase by `2 pi`, whereas (152) defined the anomaly through total phase divided by `2 pi`. If all four quantities called phase corrections are angles, all must receive that normalization. One possible repair is to redefine (153), (155) and (156) as already normalized anomaly contributions and derive them with that convention. This is a change of definitions requiring a fresh calculation, not a demonstrated recovery of the present formula.

**Anchors: page_146_line_052–058; page_147_line_003–015.** The quoted electron residual is consistent with the printed rounded table: the uncertainty in `1.159652181(13) × 10⁻³` is `1.3 × 10⁻¹¹`, so the central residual `10⁻¹²` is about `0.077` quoted standard deviations. The muon residual is `3.2 × 10⁻¹¹`, about `0.22` of the printed experimental uncertainty. These are arithmetic comparisons of supplied table entries. They do not establish that (153)–(157) produce those entries, or that the inputs support the precision. A replay must identify which alpha is used, propagate rounding and empirical errors, and compare the result after correcting the normalization defects.

The WP25 entry is the full Standard Model combination, incorporating lattice HVP along with other contributions, rather than a lattice-only prediction. The manuscript explicitly writes `sigma_exp`; its `2.6 sigma_exp` central distance should therefore not be criticized as a calculation using combined uncertainty. It nevertheless does not establish a statistically significant Standard Model discrepancy or superior predictive accuracy of the proposed formula. The PDG gives `38(63) × 10⁻¹¹` for experiment minus theory, compatible with zero. The ratio of central residuals alone is not an uncertainty-aware comparison. [WP25, abstract](https://arxiv.org/abs/2505.21476); [PDG 2025, equations 56.1–56.3](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-g-2-muon-anom-mag-moment.pdf).

The tau number has not been independently reconstructed here. The claimed future sensitivity of Belle II and CLIC must be matched to a specific observable, luminosity, polarization assumption and error target. The cited references have not yet been fully audited for that claim. A future measurement channel and an achieved precision are distinct. The claimed factor 107 relative to the 2020 result also remains to be replayed with its exact reference and convention.

**Price:** supply the physical magnetic-moment map, curve and connection; derive each coefficient and normalization; specify all spectral domains; publish exact reproducible input provenance and a numerical error budget. The present table does not repair the analytic omissions.

## 2. The proposed interaction vertex and selection rule

**Anchors: page_147_line_018–044.** In (158), the stated degrees are one for `A_W`, two for the quark eigenform and one for the lepton eigenform. Their wedge is a four-form on S3. It vanishes pointwise as an alternating form, and cannot be integrated as a scalar by appending `dvol_S3`. A matrix trace contracts representation indices, not differential-form degree. `four_form_on_three_dimensions` checks the fiberwise vanishing with actual Mathlib alternating maps. A replacement vertex needs explicit Hodge operations or contractions and a legitimate top-degree integrand; its nonvanishing and physical interpretation must then be proved.

The proposed `W q lepton` interaction is also not the usual charged-current W vertex: a color-singlet W and lepton do not contract a lone color-triplet quark into a color singlet. The Standard Model charged current connects up-type and down-type quarks, with a separate lepton–neutrino current. The manuscript must specify different representations if a different interaction is intended. [PDG 2024 CKM review, equation 12.2](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-ckm-matrix.pdf).

Equivariance of a restriction does not imply it is nonzero on every mode. A nonzero projected mode does not ensure overlap with a specified lepton mode, and nonzero pointwise terms do not preclude cancellation in an integral. Earlier failures of Theorem 42 and Corollary 15 therefore remain relevant.

The expressions `S5/S3` and `S7/S5` are not defined homogeneous quotients by a sphere inclusion alone. Even a fiber quotient with fibers S5 would have dimension two in S7, whereas CP2 has real dimension four. The text must provide the actual action, quotient and induced measure before using a volume ratio as a coupling. The use of electroweak labels `g,g'` in the proposed strong-coupling paragraph also needs a physical normalization dictionary.

**Anchors: page_147_line_046–053.** The canonical Hopf contact form is invariant under the fiber action. Pullback commutes with the exterior derivative, so `d alpha` is invariant too: its fiber weight is zero, not plus or minus one. Hence `alpha wedge d alpha` is also invariant. If the corresponding operator is defined equivariantly, it preserves weights. `invariant_derivative` checks the commuting-map implication, `commuting_operator_preserves_weight` checks preservation of eigenspaces, and `commuting_diagonal_has_no_distinct_weight_entry` checks the corresponding matrix selection rule. Identifying pullback, exterior derivative and the actual domain is a written geometric bridge. A three-form also does not itself specify a degree-preserving mass operator.

**Price:** define a correctly typed, representation-invariant vertex and mass operator. Derive any charged component and its actual fiber weight. An invariant curvature cannot supply the asserted nearest-neighbor shift.

## 3. Quark matrix construction and its spectrum

**Anchors: page_148_line_003–034.** The matrix in (160) is Hermitian as an abstract matrix. Its physical origin is not established. Up-type and down-type are charge sectors, not the two chiralities. A general Dirac mass matrix has separate left and right unitary diagonalizations; using a Hermitian presentation requires a stated basis choice and a correct left-handed weak-current map. [PDG 2024 CKM review, equations 12.1–12.2](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-ckm-matrix.pdf).

The free eigenvalues of `star d` on S5 are not automatically the real nonlinear mass formulas of section 8.17; the earlier skew-adjoint convention problem persists. Orthogonality requires one self-adjoint or normal realization on a common Hilbert domain. Distinct winding labels alone do not establish it. The connection term in `star(d + A_h + phi_m wedge)` needs its representation action and wedge convention, and preservation of the stated coexact domain needs proof.

For `S5 = SU(3)/SU(2)`, the isotropy algebra is `su(2)`, not `su(2)+u(1)`. The tangent complement has real dimension five. The complex two-dimensional complement used in the text describes the four-dimensional CP2 horizontal part and omits the remaining direction. A suitable horizontal decomposition can be introduced, but it is extra structure and not this quotient equality. The Hopf circle action, the chosen `U(1)_Y` generator, and the relation between Fourier weight and Beltrami level must be explicitly distinguished. A charged component of a coset form could have a weight; the preceding curvature argument does not prove its weight is one.

The arithmetic `2 × 2 pi/6 = 2 pi/3` in (161) is correct. The two identifications used to obtain it are unproved: form degree is not generally the charge under a fiber representation, and a framing count is not automatically a Chern–Simons level. A p-form may contain components of different fiber weights.

**Anchors: page_148_line_035–048; page_149_line_003–026.** In (162), wedging a two-form with `phi_m` produces a three-form. Its displayed L2 pairing with a two-form is not the asserted same-degree inner product. In a graded orthogonal sum it is zero. The missing Hodge star from `B_cov` would restore degree, but that is a corrected operator whose matrix element must be calculated. The knot complement written is `S5 minus K`, which is five-dimensional for an embedded knot; the three-dimensional Seifert description of `S3 minus K` cannot be substituted without an explicit restriction or fibration. Forms on different knot-complement domains also need a common realization before they can be matrix elements of one mass matrix.

The six horizontal and four mixed two-form components count the pointwise split for a rank-four horizontal distribution plus one fiber direction. The ratio `4/6` is not thereby an integral amplitude: dimension counts do not determine how an eigenform distributes its norm. The disk orbifold with exceptional orders two and three has Euler characteristic `−1/6`, as checked in `trefoil_orbifold_euler`. By contrast, an ordinary disk base for the unknot has Euler characteristic one; an annulus base for the Hopf link has zero. Calling both zero is incorrect under those stated standard presentations. None of these Euler characteristics alone derives the proposed `2/3` matrix-element factor.

There is an additional spectral consistency problem. Write the real chain matrix with diagonal `a,b,c` and adjacent entries `x,y`. Then

\[
\det R=abc-ay^2-cx^2.
\]

If the proposed coupling equalities are used, `x²=ab` and `y²=(4/9)bc`, the determinant is `−4abc/9`, not `abc`. Both identities are checked in the formal module. This does not assert that a negative Hermitian eigenvalue by itself is an impossible Dirac mass; signs can be rephased. It proves that the original diagonal entries cannot simply remain the full physical spectrum after adding these couplings. The eigenvalues or singular values and their relation to the earlier mass table must be recomputed. The text's approximate proportionalities need explicit constants and remainder bounds before this conditional calculation becomes a numerical prediction.

## 4. CKM values and the CP obstruction

**Anchors: page_149_line_027–049; page_150_line_003–029.** The proposed leading angle formulas require simultaneous treatment of both sectors. The up-sector contribution `0.041` omitted in the Cabibbo estimate exceeds fifty of the table's quoted errors `0.0008`; `omitted_cabibbo_term_exceeds_fifty_errors` checks that arithmetic. With the shared leading phase, the leading two-sector difference would be approximately `0.223 − 0.041 = 0.182`, not `0.223`. This is a diagnostic of an uncontrolled approximation, not an exact diagonalization result. The text itself retains up-sector cancellation for Vcb. A consistent calculation must retain it for Vus too.

The decimal Vcb evaluation, quark input masses, their precision and common renormalization convention have not been independently reconstructed. Comparison of physical quark mass ratios requires a specified common scale and scheme. The two displayed pulls, `−1.5` and approximately `+0.6`, follow from the printed rounded inputs. Calling both within two errors is consistent with that table; calling both within the quoted one-error bands on p.153 is not.

**Anchors: page_150_line_031–046.** Let both matrices have arbitrary real diagonal entries and real edge magnitudes, but the same unit complex edge phases `u,v`, exactly as asserted in the proof. Set

\[
D=\operatorname{diag}(1,\bar u,\bar u\bar v).
\]

Then `D†D=I`, and `D† M_q D` is real symmetric for either sector. The real spectral theorem supplies orthogonal matrices `O_u,O_d` diagonalizing these two real matrices. Thus valid diagonalizers are `U_u=D O_u` and `U_d=D O_d`, and their mixing matrix is `O_uᵀ O_d`, real. Every imaginary quartet, including the stated Jarlskog invariant, vanishes. Generation-dependent real diagonal entries do not change the argument.

`shared_phase_pair_has_real_mixing` proves existence of both unitary diagonalizers and vanishing of every such quartet for this entire matrix family, using Mathlib's spectral theorem. Supporting declarations separately check the unitary phase removal, real complexification and cancellation. The statement needs unit modulus for each phase, not any special numerical phase. It allows arbitrary different real diagonals and magnitudes in the two sectors. A choice of signs to make physical Dirac masses nonnegative can be made on right-handed fields; it does not manufacture a left-handed CP phase. Degenerate spectra require the usual care in assigning a physical mixing matrix, and do not rescue a claimed necessary nonzero CP invariant.

Therefore the claimed nonconstant-`lambda_T` sufficiency for CP violation is false for the displayed construction. The claim that constant `lambda_T` alone forces identical diagonalizers also lacks hypotheses on all remaining matrix entries. Real mixing and CP violation are different conclusions. A repair must introduce and derive relative phases that cannot be removed simultaneously, then calculate a rephasing-invariant quantity. Altering only real diagonal masses cannot do it.

**Anchors: page_150_line_047–056.** The function `F(delta_phi)` is not supplied or derived. Inferring that it must be about `0.40` from the measured Vub is a target fit, not a numerical prediction. The S9 transfer also requires the actual neutrino operator, domain and form degree; the different operators used earlier cannot be identified by merely replacing three scalar coefficients.

## 5. PMNS hierarchy and oscillations

**Anchors: page_151_line_003–031.** Mild mass hierarchy can make an assumed off-diagonal coupling less perturbative. It does not determine PMNS angles. With the illustrative ratios `1:9:51`, the adjacent coupling-to-gap ratios are about `3/8` and `sqrt(459)/42`, conditional on unit proportionality constants. These motivate a qualitative size discussion, not a prediction of 33.4 degrees. The charged-lepton diagonalizer and its relative alignment with the neutrino diagonalizer are also required. Two spectra alone cannot specify that alignment. The word “generically” needs a defined family and measure, and the omitted proportionality constants need determination.

The parity explanation for opposite signs of `C5` and `C9` fails as written: the displayed indices two and four have the same parity; so do the ambient complex dimensions three and five. A different sign rule must be stated and derived, not attributed to their parity.

**Anchors: page_151_line_032–045; page_152_line_003–055.** Noncommutation of a restriction with a mass operator does not make a set of maximally overlapping projections an orthonormal basis. Restrictions can lose rank or norm. The claimed unitary PMNS relation requires a common three-state Hilbert realization, orthonormal bases and the physical charged-current definition. Theorem 62 did not calculate the overlap integrals attributed to it here.

Conditional on those premises, the convention in (168) consistently gives

\[
P_{\alpha\to\beta}=\left|\sum_k\bar U_{\beta k}U_{\alpha k}
 e^{-i m_k^2L/(2E)}\right|^2.
\]

This is the usual vacuum, coherent, ultrarelativistic propagation formula in natural units after removing a common phase. It is not an exact consequence of unequal masses alone: the physical dispersion relation, `E much greater than m`, nontrivial overlaps and the approximation identifying travel time with baseline are supplied. Matter effects, wave-packet coherence and the curved-base approximation need separate treatment. The squared masses and standard oscillation-length expression are not a new derivation of the Hopf-to-neutrino identification. Commensurate unequal frequencies can also oscillate; incommensurability is neither established nor necessary. The ratio 32.8 remains conditional on the supplied mass splittings, whose index and empirical comparison issues were recorded in the previous review.

**Price:** calculate both physical mass matrices and their unitary relation, including charged leptons; derive or supply the propagation law with its validity limits; then evaluate probabilities with actual coefficients and uncertainties.

## 6. Units, holonomy and charge

**Anchors: page_153_line_018–042.** Labeling physical identifications is useful, but the asserted single-parameter closure has not been established. The measured Fermi constant and its relation to v are physical input. Identifying v with a connection norm is not a gauge-invariant statement without a gauge and normalization prescription. It is more than choosing a system of units. Also `G hbar/c³` has the dimensions of length squared, not a dimensionless constant as line 040 lists. It can be made dimensionless only after specifying a length scale.

**Anchors: page_154_line_004–011.** Given the chosen Lorentzian metric and a nonzero null tangent, the horizontal speed divided by the fiber time scale is one by the null equation. This is a conditional metric identity, not a derivation of the measured SI speed or of Lorentzian physics from a Riemannian metric. A globally defined connection form must replace the locally written `d phi` on a nontrivial Hopf bundle. If the compact circle direction itself is made timelike, its fibers are closed timelike curves. A proposed unwrapping must be globally defined and reconcile the changed topology with the later periodicity arguments.

**Anchors: page_154_line_012–024.** Connection coefficients and representation weights are conflated. A trivial complex line bundle on a circle has connections with arbitrary real flat holonomy parameter and well-defined sections. Integer weights are required for characters of the circle, as the existing `GaugeChargePhaseDescent.lean` formalizes, not for every connection coefficient. First Chern integrality concerns curvature periods over two-cycles, not all one-loop holonomies. Furthermore `exp(2 pi i)=1` is trivial group holonomy, even when a chosen real representative of the integrated connection is `2 pi`.

The bundle written `S3 ×_{U(1)} C` is over CP1, while the next argument refers to CP4. State the intended associated bundle consistently. A horizontal lift of a closed base loop need not close; its endpoint discrepancy is precisely holonomy. It is not generally a closed loop in the vertical fiber whose winding can be assigned. Integer Fourier eigenvalues of `−i hbar partial_phi` are a separate valid conditional fact on periodic functions, requiring a physical angular-momentum identification.

**Anchors: page_154_line_025–042.** A circle has intrinsic dimension one and no intrinsic tubular cross-sectional diameter. A tube needs additional embedding and radius data. Identifying an independently supplied tube diameter with a Planck length is an added physical input. If the Planck length is defined through hbar, c and G, solving the same definition for hbar is not an independent prediction. The displayed SI number needs a separate numerical derivation and input audit. The claim that Planck length is a proved smallest physical length is not established here. A finite transverse size alone also does not quantize all longitudinal modes without a compact domain or appropriate boundary problem.

Integer Chern flux does not by itself assign each particle's electric charge. The representation weights and a physical charge normalization must be supplied. In particular, naming e as the electron charge while asserting that all particle charges are integer multiples needs reconciliation with the quark assignments. The abstract integrality theorem and its physical dictionary are different obligations.

## 7. The fine-structure ratio and its claimed uniqueness

**Anchors: page_155_line_003–024.** The displayed formula is

\[
\alpha=\frac{2\operatorname{Vol}(S^2)}{\operatorname{Vol}(S^4)^2\operatorname{Vol}(\mathbb{RP}^1)}
\left(\frac{\operatorname{Vol}(S^9)}{2^5\,5}\right)^{1/4}.
\]

Its numerical evaluation has not been independently replayed. The discrepancy of its printed inverse `137.0360824` from the printed experimental `137.0359991(2)` is, however, exactly `416.5` of that printed uncertainty; `printed_alpha_pull` checks the rational arithmetic. The manuscript claims only approximate significant-figure agreement at this point. That statement must not be inflated into agreement within experimental precision. The use of alpha in the much more precise magnetic-moment table must be traced consistently; no numerical magnetic residual from this alpha is claimed here without a replay.

Integrating a curvature two-form over S9 requires a specified contraction or additional factors to produce a nine-form. Its pullback to the one-dimensional fiber is zero, so the description of alpha as that fiber's share of integrated curvature is not yet a defined observable. Step 1 does not specify the O'Neill curvature scalar or fraction being used; the number `1/9` needs the actual calculation. Two photon polarizations are not emission and absorption. Neither that count nor the phrase spectral weight derives `2 Vol(S2)`.

Step 2 does not derive two S4 volume factors from the existence of a squared electric charge, or an RP1 volume from a real gauge field. Step 3 uses the correct standard sphere-to-complex-ball volume ratio `2n`, but the extra factor `2^(n−1)` called orientational is not derived by that identity. The determinant power relation also requires a specified positive or absolute curl operator, zero-mode removal and relation to its square; the whole Hodge Laplacian cannot be silently substituted for a restricted square.

**Anchors: page_155_line_025–045.** Under a common length scaling r, the literal volumes scale as `r²,r⁴,r,r⁹`. Consequently the fourth power of the proposed ratio scales as `r^(−19)`. `volume_ratio_scale_power` proves the rational identity for arbitrary nonzero denominator volumes and r. For positive scale and positive volumes, the ratio itself scales as `r^(−19/4)`, contradicting the asserted degree-zero homogeneity for literal metric volumes. One can instead stipulate dimensionless unit-radius volumes, but that normalization must be admitted and does not prove the printed scaling statement.

The SO(10) invariant-form argument also needs replacement. The Hopf contact/curvature data selects a complex structure and has unitary symmetry; the full round-sphere SO(10) action need not preserve it. The new Lean module checks an explicit diagonal orthogonal matrix of determinant one: reflect the imaginary directions of the first two complex coordinates and fix all others. It changes Mathlib's standard skew form J. The checked witness also gives a fixed unit point in the third real coordinate and two perpendicular tangent directions on which the form value changes from minus one to one. Thus the failure is not confined to a radial direction. Identifying this standard form restriction with the smooth Hopf curvature remains a written geometric bridge. The broader SO(9) isotropy classification of invariant alternating tensors remains written, not formally checked here. Characteristic classes are not thereby generators of the ring of SO(10)-invariant differential forms asserted in the source. The continuation of Lemma 9 on p.156 must be read before its remaining conditions are assessed.

**Price:** define the admissible geometric data and symmetry group, select a genuine scalar observable, derive its normalization and determinant relation, prove an actual uniqueness statement in that defined class, and compare its evaluated value with empirical precision. Unit-volume arithmetic and a close decimal do not supply these steps.

## Formal and coverage limits

The new module has thirty checked declarations: two contact-normalization identities, one alternating-form dimension theorem, three commuting-map constraints, thirteen shared-phase/spectral/mixing statements, two determinant identities, three exact orbifold or supplied decimal comparisons, one volume-scaling identity and five SO(10)/standard-form witness statements. It does not formalize the entire smooth Hopf construction, physical vertices, spectral regularization, measured constants or experimental apparatus. `flavor_phase_lean_receipt.json` binds the successful declaration list, source hash, tool version and permitted axioms. The existing Rust implementation is reused unchanged. The expanded raw graph preserves both reference components; the condensed view passes the owning validator. These are structural checks, not acceptance of the new claims.

Every substantive fragment in this ten-page range now has a provisional assignment. Explicit source references and inferred support are marked separately in 135 new source links. The five earlier forward-reference assessments are updated. Both reference components are retained: the earlier mass-argument component and the Theorem 66/Lemma 8 formula-reference/support loop. The latter may involve reference to a definition rather than assumed proof of the formula; it does not establish logically circular reasoning. The corrected projection preserves every one of the 708 decomposition records and all 344 external source edges, with twelve internal edges recorded separately and eight non-inferential membership edges. Final semantic completeness and the unread continuation remain open. The full audit remains incomplete, and no correspondence, publication, commit or push has been performed for this review.

## Later measurement-source correction

The pp.206–215 review checks the original measurement sources. The electron table uncertainty is inflated by a factor of 100 relative to Fan et al.; the previously recorded 0.077 ratio is arithmetic on misquoted empirical input. The muon comparison uses a world-average central value while calling it the FNAL result, and gives 146 instead of 145 for the world-average last-digit uncertainty. Its approximately 0.22 pull survives relabelling. The WP25 central-residual ratio is 385/32, approximately twelve, and remains distinct from a combined-error or model-selection comparison. The three corresponding ledger assessments preserve their prior versions and link to renormalization_predictions_pending_review.md.
