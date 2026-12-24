# Pointwise versus uniform ray continuity for frame functions on Q(i)^3

Assessment updated 2026-11-03 after independent review of PR #500 at
`45b0b093921aa0281969f92da18694e2e89c3cc4`. AuthorityEffect: None.

Full findings, independent rebuild evidence, and the handoff to Claude are in
[the review](pr500_review/review.md) and [its manifest](pr500_review/manifest.json).

## Distinct questions and statuses

- **TFQ-1055 / FQ-GLEASON-QI3-FRAME-FUNCTIONS:** the original statement has **no continuity
  hypothesis**. Its unrestricted quadratic-rigidity assertion is REFUTED, even for nonnegative
  functions, by `exoticQi3_isNonnegFrameFunction` and `exoticQi3_not_quadratic`. The original
  decision question is retained verbatim; the zero-one and specified-extension alternatives
  have their separate negative answers. This is not an open pointwise-continuity statement.
- **TFQ-1056 / FQ-GLEASON-QI3-UNIFORM-RAY-CONTINUITY:** CONDITIONAL on uniform ray continuity.
- **TFQ-1057 / FQ-GLEASON-QI3-POINTWISE-TO-UNIFORM:** OPEN; signed and nonnegative cases separate.
- **TFQ-1058 / FQ-GLEASON-FRAME-CARRIERS:** the supplied carriers and frame definitions only.
- **TFQ-1059 / FQ-GLEASON-C3-CONTINUOUS-FRAME-FUNCTIONS:** the proved continuous signed C^3 theorem, CONDITIONAL on continuity away from zero.
- **TFQ-1060 / FQ-BORN-QI3-CONTINUUM-COMPLETION:** CONDITIONAL packaging in
  `fm/lean/Sciences/Physics/Quantum/GleasonBornCompletion.lean` of the existing extension lemmas into a unique complex
  density-matrix extension (`born_density_matrix_of_uniformlyRayContinuous`), Hermitian quadratic
  uniqueness (`eq_of_re_dotC_mulVec_self`), and the general quadratic converse
  (`isUniformlyRayContinuous_quadRay`, `uniformlyRayContinuous_frameFunction_iff`), conditional
  on uniform ray continuity.

TFQ-0307 remains CONDITIONAL. Its broad Born-uniqueness/operational target is not the literal
pointwise statement either. None of these results derives the Hilbert carrier or regularity
premise from finite operational data.

## What is proved

`BornFinite.GleasonBridge.born_of_uniformlyRayContinuous` assumes:

- `IsFrameFunction f`: `f : GVec -> Q`, with sum one on every nonzero orthogonal triple in
  Q(i)^3. This is signed; no positivity is assumed.
- `IsUniformlyRayContinuous f`: for every rational epsilon > 0, a rational delta > 0 works
  for **all** nonzero u,v with `raySinSq u v < delta`, where
  `raySinSq u v = 1 - |<u,v>|^2 / (<u,u><v,v>)`.

It concludes `f v = quadRay (tomographyForm f) v` for every nonzero v. The tomography
trace-one and uniqueness results are already available separately. Nonnegative inputs are
a special case and imply nonnegativity of the rational quadratic numerator.

`raySinSq` is a squared ray distance; its square root is the metric on rays. The proof
extends f to a continuous frame function on C^3 and applies the continuous complex theorem.
The independent eight-module rebuild and 308-report axiom audit pass with only `propext`,
`Classical.choice`, and `Quot.sound`. Of the reports, 302 cover all named declarations in
the four new modules, four supporting results, and two review lemmas.

Uniform continuity is supplied, not derived. A finite instrument's resolution at one
tolerance gives one epsilon-delta pair, not the for-all-epsilon guarantee. The review
formally instantiates the hypothesis with the constant frame function 1/3. The general
instance for every Hermitian `quadRay rho` is kernel-checked in `GleasonBornCompletion`
(`isUniformlyRayContinuous_quadRay`): after phase-aligning unit representatives, the Rayleigh
quotient is uniformly continuous on the compact unit sphere of `C^3`, and the squared distance of
the aligned representatives is at most `2 raySinSq(u,v)`. The modulus obtained in `GleasonBornCompletion` is
existential; `fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean` subsequently formalizes the quantitative bound
`|(quadRay ρ u : ℝ) - (quadRay ρ v : ℝ)| ≤ 2 * (ρ.coeffNorm : ℝ) * √(raySinSq u v)`
(`abs_quadRay_sub_le_sqrt`, `sq_quadRay_sub_le`) and the explicit rational modulus
`rationalRayModulus B ε := if B ≤ 0 then 1 else ε² / (8 * B²)`
(`isUniformlyRayContinuous_quadRay_constructive`). `GleasonBornCompletion` packages
the extension of a nonnegative uniformly ray-continuous frame function as a unique positive
semidefinite trace-one complex matrix (`born_density_matrix_of_uniformlyRayContinuous`) and
characterizes the uniformly ray-continuous frame functions on `Q(i)^3` as exactly the trace-one
rational Hermitian Rayleigh quotients (`uniformlyRayContinuous_frameFunction_iff`).

## The remaining pointwise question

Does `IsArchimedeanContinuousEverywhere f` (pointwise epsilon-delta continuity at each
nonzero rational vector, using `distSqVec`) imply uniform ray continuity for a frame
function? The signed version implies the nonnegative version, which is enough for the
probability-valued target. Neither is settled by this review.

For arbitrary functions on a dense noncompact domain, no: on Q intersected with [0,1],
take h(q)=1 above sqrt(2)/2 and h(q)=0 below it. It is locally constant at every rational
point but not uniformly continuous. This is a topological illustration, not a frame function.

## What the near-maximum argument does and does not show

First restrict to a bounded-above frame function before choosing a rational p with
`f(p) > sup f - epsilon`. Nonnegative frame functions satisfy 0 <= f <= 1 by completion
of each ray to a frame. Such boundedness is not supplied for the general signed,
pointwise-continuous rational case.

The known near-maximum descent gives an epsilon loss per step. The constructed chains
lengthen near equal latitudes, and no argument controls the accumulated loss while the
rational near-maximizing pole changes with epsilon. This is a failure of the attempted
proof, not a lower bound on every possible argument. The uniform bridge avoids it by
extension and compactness: an actual maximum exists on the complex sphere and may be at
an irrational ray. Uniform continuity does not make a fixed rational pole a maximizer.

Two-step products `(1+ti)(1+si)=a+bi` obey `b^2+4(a-1)=(t-s)^2 >= 0`, even with real
parameters, so they are not dense in C. The earlier two-step density claim remains withdrawn.
However, this is not a new obstruction to arbitrary finite-chain approximation:
`GleasonReal.exists_chain_eq` expresses every m with |m|>1 as a finite real-parameter
product. For that fixed length N, the product is continuous in R^N and Q^N is dense, so
rational products approximate m. All factors have modulus >=1, and approximation from
outside reaches the unit circle in the closure. Thus the closure of **all finite** rational
products is exactly {|m|>=1}, not C. This paragraph is a paper deduction from the checked
real theorem, not a new Lean declaration. It gives neither a uniform length bound nor
the required accumulated-error control.

## Counterexamples and a constructive search target

A zero-weight residual supported in an angular cap of radius <45 degrees vanishes if
each ray completes to an admissible rational orthogonal frame: a frame can meet that cap
in at most one ray, and the frame identity forces its value to zero. This excludes that
support construction only. It shows in this model neither that a counterexample must be a Zorn/Hamel
object nor that a finite description or finite search could never discover one.

The existing selective-oscillation results at `tomo_e1` rule out continuity everywhere
for the cited nonzero finite valuation combinations under their explicit prime/system
hypotheses. The cited declarations do not prove that every `sp` is discontinuous at every
ray; “nowhere continuous” is therefore not used as a formal result here.

For the nonnegative case, try fixed-ray oscillation propagation or exact rational frame
certificates which bound a residual value at x by values near the fixed tomography anchors
with coefficients bounded independently of the approximation tolerance. The full review
states a sufficient certificate inequality. Finite exact search can suggest and verify
individual certificates; a global theorem needs a symbolic family with the coefficient
bound proved. Projector linearity must not be silently assumed, since it already implies
the desired rigidity. The review also gives a separate effect-additive route and the
additional obligations for arbitrary complex states, higher finite dimensions, and
infinite-dimensional trace-class states.

## Phase 2 finite and exact-arithmetic Gleason model (`fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`)

`fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean` (checked by the nine-module Gleason audit in
`dag/derivations/evidence/lean_receipts/gleason_lean_audit.json` across 1,078 declarations using only `propext`,
`Classical.choice`, and `Quot.sound`, with companion exact rational certificate checks in
`code/rust/sciences/physics/quantum_physics/verification/gleason_checks/finite.rs` (run `gleason-checks finite --check`) and
`dag/derivations/evidence/lean_receipts/gleason_finite_model_receipt.json`) formalizes the finite and exact-arithmetic
Gleason model over $\mathbb{Q}(i)^3$:

1. **Five-way distinction of "finite":**
   - **(i) Genuinely finite measurement scenario (`FiniteFrameScenario`):** a finite list of
     nonzero rays and admissible orthogonal frames. Every global `IsFrameFunction` restricts
     to a scenario valuation (`global_frameFunction_restricts_to_scenario`). The 9-ray
     single-frame scenario (`nineAnchorSingleFrameScenario`) admits a $\{0,1\}$-valued
     deterministic valuation (`nineAnchorSingleFrameScenario_admits_zero_one`), whereas the
     49-ray `NoColouring` scenario excludes $\{0,1\}$ valuations (`no_zero_one_frame_function`)
     while global $\mathbb{Q}(i)^3$ still admits the $\{0, 1/3, 2/3\}$-valued nonquadratic frame
     function `exoticQi3` (`finite_scenario_vs_global_frame_dichotomy`).
   - **(ii) Finite-dimensional vector space over an infinite field ($\mathbb{Q}(i)^3$):**
     exhibits an infinite family of pairwise non-collinear rays (`rayFamily_raySinSq_pos`) and
     orthogonal frames (`frameFamily_isFrame`).
   - **(iii) Finite collection of fixed tomography anchors and completing partners:** any
     zero-weight residual vanishing on the 9 tomography anchors (`nineAnchorsList`) also
     vanishes on all 6 completing axis-plane bisector partners (`sixBisectorPartnersList`,
     `vanishes_on_six_bisector_partners`), yielding 15 fixed zero rays in total.
   - **(iv) Finite presentation or certificate (`FixedAnchorBound`):** formalizes the
     fixed-anchor bound $|g(x)| \le A \max_{y \in Y} |g(y)| + B r$ over all bounded zero-weight
     anchor-vanishing residuals $g$ (`|g| \le B`).
   - **(v) Directed family of finite approximations:** formalizes the sufficiency theorem
     (`fixedAnchor_sufficiency_of_pointwiseRayContinuous_at_anchors`) showing that if a target
     ray $x$ admits a fixed $A \ge 0$ and finite probe lists $Y$ approaching `nineAnchorsList`
     in `raySinSq` with $r \to 0$, then every bounded zero-weight anchor-vanishing residual
     that is pointwise ray-continuous at the 9 anchors vanishes at $x$.

2. **Normalization and boundedness consequences:**
   - Origin normalization (`normalizeAtZero`) preserves `IsFrameFunction` and
     `IsZeroWeightFrameFunction` (`normalizeAtZero_isFrameFunction`,
     `normalizeAtZero_isZeroWeightFrameFunction`).
   - Nonnegative frame functions satisfy $|f(v) - \text{quadRay}(\text{tomographyForm}(f), v)|
     \le 1 + \text{coeffNorm}(\text{tomographyForm}(f))$ on every nonzero ray
     (`abs_residual_le_one_add_coeffNorm_of_nonneg`), and $\le 1$ whenever
     $0 \le \text{quadRay}(\text{tomographyForm}(f), v) \le 1$
     (`abs_residual_le_one_of_nonneg_and_quadRay_bounds`).

3. **Exact bridge from operator-level effect additivity to ray-level quadratic rigidity:**
   - Establishes the explicit bijection between `GVec` and `Fin 3 -> GaussRat` (`vecOfGVec`,
     `gvecOfVec`) and between $3 \times 3$ Hermitian Gaussian-rational matrices and `HermForm3`
     (`hermForm3OfGaussMatrix`, `gaussMatrixOfHermForm3`, `hf_eq_quadNum_hermForm3OfGaussMatrix`).
   - Shows that every operator-level `EffectValuation (HermitianCarrier.space 3)` restricts on
     rank-1 projectors `P (vecOfGVec v)` to `quadRay (hermForm3OfDensity W) v`
     (`effectValuation_rankOne_eq_quadRay`), inducing a nonnegative frame function that factors
     linearly through `rayProj` (`rayValuationOfEffect_factorsThroughRayProjLinear`) with zero
     tomography residual (`rayValuationOfEffect_residual_eq_zero`).
   - Shows that operator-level effect additivity excludes `exoticQi3` and every prime-indexed
     counterexample $(1 + \text{sp}_p)/3$ without any topological continuity hypothesis
     (`no_effectValuation_induces_exoticQi3`, `no_effectValuation_induces_sp`).

4. **Exact rational equivalence of vector-level and projective ray-level pointwise continuity:**
   - Establishes the rational inequality `raySinSq u v₀ <= distSqVec u v₀ / normSqVec v₀`
     (`raySinSq_le_distSqVec_div`) and the exact orthogonal projection identity
     `distSqVec (GVec.smul (projScalar u v₀) u) v₀ = normSqVec v₀ * raySinSq u v₀`
     (`distSqVec_projScalar_smul`).
   - Concludes `IsPointwiseRayContinuousAt g v₀ <-> IsArchimedeanContinuousAt g v₀` and
     `IsPointwiseRayContinuous g <-> IsArchimedeanContinuousEverywhere g` for all
     scale-invariant ray functions (`isPointwiseRayContinuousAt_iff_isArchimedeanContinuousAt`,
     `isPointwiseRayContinuous_iff_isArchimedeanContinuousEverywhere`).

5. **Fixed-anchor certificate structure, meridian pair antisymmetry, prime-valuation and
   coordinate-plane obstructions, and Chinese Remainder collisions (`TFQ-1057`):**
   - **Exact 2-frame meridian antisymmetry:** for every zero-weight residual $g$ vanishing on
     the 9 anchors, $g(1,1,1) + g(-2,1,1) = 0$ (`residual_witness111_add_neg211_eq_zero`), and
     for every $t \ge 0$, $g(1,1,1) + g(-2,1,1) = g(1+t, 1, 1) + g(-2, 1+t, 1+t)$ with
     $(1+t,1,1) \to e_1$ and $(-2,1+t,1+t) \to e_{23}$
     (`meridian_pair_sum_eq_approaching_anchors`).
   - **Prime-valuation obstruction (`fixedAnchor_prime_valuation_obstruction`,
     `fixedAnchor_remainder_ge_one_of_even_vpRat`):** any `FixedAnchorBound A r Y x` with
     $A \ge 0$, $r < 1$, and $\text{sp}_p(x) \ne 0$ for an inert prime $p$ must include a probe
     $y \in Y$ with odd $p$-adic norm valuation `vpRat p (normSqVec y) % 2 != 0`.
   - **Coordinate-refined 3-adic residuals (`s3_leadX`, `s3_leadAll`) and coordinate-plane
     obstruction (`fixedAnchor_obstruction_of_not_isLead3All`):** `s3_leadAll` is a bounded
     zero-weight anchor-vanishing residual (`|s3_leadAll| <= 1`) with
     `s3_leadAll witness_111 = 1` that vanishes on the union of the three coordinate planes
     `u.x = 0 \/ u.y = 0 \/ u.z = 0` (`s3_leadAll_eq_zero_of_coord_zero`), forcing $r \ge 1$
     whenever all probes satisfy `~ isLead3All y`.
   - **Chinese Remainder Archimedean/3-adic collision sequence (`crtApproachE1`):**
     `crtApproachE1 m = (1 + 9*(m+1), 1, 1)` satisfies `s3_leadAll (crtApproachE1 m) = 1` for
     every $m \in \mathbb{N}$ (`crtApproachE1_s3_leadAll_eq_one`) while converging in projective
     ray distance `raySinSq` to `tomo_e1 = (1, 0, 0)` at rate $\le 2 / (1 + 9(m+1))^2$
     (`crtApproachE1_raySinSq_tomo_e1_le`).

6. **Explicit proof-obligation separations:**
   - Moving rational near-maximizers without a rational maximizer for $- (3q^2 - 1)^2$ on
     $\mathbb{Q}$ (`three_mul_sq_ne_sq`,
     `moving_rational_near_maximizer_no_rational_maximizer`).
   - Linear accumulation $L\varepsilon$ of step-wise $\varepsilon$ chain drift
     (`chain_step_error_accumulates`, `linearDriftChain_attains_bound`).
   - Scale-invariant $\{0,1\}$-valued Dedekind ray cut `dedekindRayCut` on
     $\mathbb{Q}(i)^3 \setminus \{0\}$ across the irrational cone $3|u_y|^4 = \|u\|^4$
     (`dedekindRayCut_isScaleInvariantOnRays`, `dedekindRayCut_gap_ne_zero`,
     `dedekindRayCut_jump_on_pell_pair`).

7. **Track A (General-Value Rational Piron–Soler Chain & Polar–Equatorial Transfer) and Track B
   (Irrational-Locus / Dedekind-Cut Frame Stress Tests) on $\mathbb{Q}(i)^3$ (`TFQ-1057`):**
   - **Track A (Rational Piron–Soler Chain & Polar–Equatorial Transfer):**
     - General rational Piron orthogonal subadditivity (`rational_piron_subadditivity`,
       `nonneg_frameFunction_ortho_le_one_sub`) and equatorial pole-deficiency decomposition
       `f(y) + f(\text{eqOrtho}(y)) = 1 - f(e_1)` (`isFrame_tomo_e1_eqOrtho`,
       `equatorial_pair_sum_eq_one_sub_pole`).
     - General two-frame meridian–Kelvin polar–equatorial bridge (`meridian_kelvin_universal_bridge`,
       `meridian_kelvin_zeroWeight_bridge`, `meridianOrtho_raySinSq_eq`): for any frame function $f$
       (without assuming $f(e_1) = 1$ or nonnegativity) and any $y \in e_1^\perp \setminus \{0\}$,
       subtracting the equatorial frame $(e_1, y, \text{eqOrtho}(y))$ from the meridian frame
       $(e_1 + y, \text{eqOrtho}(y), \text{meridianOrtho}(y))$ yields
       $f(e_1 + y) - f(e_1) = f(y) - f(\text{meridianOrtho}(y))$ with identical projective ray distances
       $\text{raySinSq}(e_1 + y, e_1) = \text{raySinSq}(\text{meridianOrtho}(y), y) = \|y\|^2 / (1 + \|y\|^2)$.
       Consequently, pointwise ray continuity at the single pole `tomo_e1` implies uniform meridian
       ray continuity across all equatorial directions $y \in e_1^\perp \setminus \{0\}$ with the
       same modulus $\delta(\varepsilon)$ (`meridian_uniform_equatorial_continuity_of_pole_continuous`).
     - Exact zero-slack Piron step–partner bridge and projective ray-distance duality
       (`piron_zero_slack_step_partner_bridge`, `piron_symmetric_step_partner_balance`,
       `pironStep_pironPartner_raySinSq_eq`, `piron_step_continuous_of_eqOrtho_continuous`,
       `piron_three_step_zero_slack_chain_abs_le`): for every frame function $f$, nonzero $y \in e_1^\perp$,
       and $\lambda \ne 0$, $f(\text{pironStep}(y, \lambda)) - f(e_1 + y) = f(\text{eqOrtho}(y)) - f(\text{pironPartner}(y, \lambda))$
       with $\text{raySinSq}(\text{pironStep}(y, \lambda), e_1 + y) = \text{raySinSq}(\text{pironPartner}(y, \lambda), \text{eqOrtho}(y)) = |\lambda|^2 \|y\|^2 / (1 + \|y\|^2 + |\lambda|^2 \|y\|^2)$,
       so pointwise ray continuity at $\text{eqOrtho}(y)$ propagates to Piron tangent steps at $e_1 + y$
       with zero pole-deficiency slack, and opposite tangent steps $\pm \lambda$ satisfy the symmetric
       balance $f(\text{pironStep}(y, \lambda)) + f(\text{pironPartner}(y, \lambda)) = f(\text{pironStep}(y, -\lambda)) + f(\text{pironPartner}(y, -\lambda))$.
     - General 1-step, 2-step, 3-step Piron tangent chains and Pythagorean equatorial sandwich bounds
       with explicit pole-deficiency slack $1 - f(e_1)$ (`piron_general_one_step_le`,
       `piron_general_two_step_radial_le`, `piron_general_three_step_chain_le`,
       `pythagEqRot_general_sandwich`).
   - **Track B (Irrational-Locus / Dedekind-Cut Frame Stress Tests):**
     - Local constancy and pointwise ray continuity of `dedekindRayCut` on explicit rational
       neighborhoods of `tomo_e1` ($\text{raySinSq} < 1/2$) and `tomo_e2` ($\text{raySinSq} < 1/3$)
       and at **every** nonzero vector $v_0 \in \mathbb{Q}(i)^3 \setminus \{0\}$
       (`dedekindRayCut_eq_zero_of_raySinSq_tomo_e1_lt`,
       `dedekindRayCut_isPointwiseRayContinuousAt_tomo_e1`,
       `dedekindRayCut_eq_one_of_raySinSq_tomo_e2_lt`,
       `dedekindRayCut_isPointwiseRayContinuousAt_tomo_e2`,
       `dedekindRayCut_eventually_const`,
       `dedekindRayCut_isArchimedeanContinuousEverywhere`,
       `dedekindRayCut_isPointwiseRayContinuous`), exhibiting an explicit scale-invariant ray
       function on $\mathbb{Q}(i)^3 \setminus \{0\}$ that is pointwise ray-continuous everywhere
       yet fails both uniform ray continuity (`dedekindRayCut_jump_on_pell_pair`) and 3-frame
       additivity (`dedekindRayCut_not_isFrameFunction`).
     - General and `tomo_e1`-anchored orthogonal ray-distance Bessel bounds, `< 45°` polar-cap
       disjointness, and global vanishing of polar-cap-supported zero-weight residuals
       (`quadRay_rayProj_eq_one_sub_raySinSq`, `quadRay_rayProj_isNonnegFrameFunction`,
       `ortho_raySinSq_add_ge_one`, `not_both_raySinSq_lt_half_of_ortho`,
       `zero_of_zeroWeight_supported_in_polar_cap`, `quadRay_rayProj_tomo_e1_eq_one_sub_raySinSq`,
       `ortho_raySinSq_tomo_e1_add_ge_one`, `not_both_raySinSq_tomo_e1_lt_half_of_ortho`): for any
       nonzero anchor $w \in \mathbb{Q}(i)^3 \setminus \{0\}$ and any two nonzero orthogonal vectors
       $u \perp v$ in $\mathbb{Q}(i)^3$, applying `rational_piron_subadditivity` to the rank-1
       projector Rayleigh quotient $\text{quadRay}(\text{rayProj}(w)) = 1 - \text{raySinSq}(\cdot, w)$
       gives $\text{raySinSq}(u, w) + \text{raySinSq}(v, w) \ge 1$, so no two orthogonal vectors can
       both lie in the polar cap $\text{raySinSq}(\cdot, w) < 1/2$, and any zero-weight frame
       residual supported inside $\text{raySinSq}(\cdot, w) < 1/2$ vanishes on all of
       $\mathbb{Q}(i)^3 \setminus \{0\}$.
     - Refutation of 3-frame additivity for `dedekindRayCut` on the rational bisector frame
       `(tomo_e3, tomo_e12, bisector_12_neg)` (`dedekindRayCut_not_isFrameFunction`) and for any
       $\{0, 1\}$-valued 1D latitude profile at `{0, 1/2, 1}`
       (`yLatitudeFunction_std_and_bisector_constraints`, `no_zero_one_latitude_frameFunction`).
     - Two-frame Gaussian-norm latitude-halving identity
       $2 f(a, b, a + bi) = f(a, b, 0) + f(0, 0, 1)$ for coordinate-sign symmetric frame functions
       and zero-weight residuals (`isFrame_gaussianHalving_base`, `isFrame_gaussianHalving_rot`,
       `coordSignSymmetric_gaussian_halving_identity`,
       `zeroWeight_coordSignSymmetric_gaussian_halving_identity`), exit of
       `gaussianHalvingPos a b = (a, b, a + bi)` from the irrational cone $3|u_y|^4 > \|u\|^4$ for
       every $(a, b) \in \mathbb{Q}^2 \setminus \{(0, 0)\}$ (`gaussianHalvingPos_exits_irrational_cone`,
       `dedekindRayCut_gaussianHalvingPos_eq_zero`), global vanishing on $(a, b, 0)$ of any
       coordinate-sign symmetric zero-weight residual supported inside the irrational cone
       (`zero_on_xy_plane_of_subcone_zero_and_coordSignSymmetric`), and explicit obstruction for
       `dedekindRayCut` at $(a, b) = (1, 2)$ (`dedekindRayCut_isCoordSignSymmetric`,
       `dedekindRayCut_fails_gaussian_halving_at_1_2`).
     - **Target 1 (`TFQ-1057` Section 7C of `fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`) — General-anchor meridian coupling, spherical 3-frame Pythagoras identity, fixed-anchor frame isolation obstruction, and conditional `TFQ-1057` closures**:
       - **General-anchor meridian partner and zero-slack bridge**: For any anchor $a \in \mathbb{Q}(i)^3 \setminus \{0\}$ and any equatorial ray $y \neq 0$ with $\langle a, y \rangle = 0$, the meridian step `anchorMeridianStep a y = a + y` and orthogonal partner `anchorMeridianOrtho a y` $= -\|y\|^2 a + \|a\|^2 y$ satisfy $\langle a+y, w(a,y) \rangle = 0$ (`inner_anchorMeridianStep_anchorMeridianOrtho`), non-vanishing (`addVec_a_y_ne_zero_of_ortho`, `anchorMeridianOrtho_ne_zero_of_ortho`), and share cross-product axis $a \times y$ (`isFrame_anchor_meridian_base`, `isFrame_anchor_meridian_rot`), yielding the exact Kelvin bridge $f(a+y) - f(a) = f(y) - f(w(a,y))$ (`anchor_meridian_kelvin_bridge`, `anchor_meridian_zeroWeight_bridge`) with equal step distances $d_{\text{ray}}^2(a+y, a) = d_{\text{ray}}^2(w(a,y), y) = \|y\|^2/(\|a\|^2 + \|y\|^2)$ (`anchorMeridianOrtho_raySinSq_eq`). Pointwise continuity at any finite anchor list yields a single shared modulus $\delta = \min_i \delta_i > 0$ simultaneously governing meridian steps across all anchor equators (`finite_anchors_pointwiseRayContinuous_common_delta`, `finite_anchors_uniform_equatorial_continuity_of_anchors_continuous`, `multi_axis_uniform_equatorial_continuity_of_axes_continuous`, `nine_anchor_uniform_equatorial_continuity_of_anchors_continuous`).
       - **Spherical 3-frame Pythagoras identity, fixed-anchor frame isolation obstruction, and 2-step vs. $<1/8$ dichotomy**: Because $\text{quadRay}(\text{rayProj}(a))$ is a nonnegative frame function of weight $1$, every orthogonal 3-frame $\{u, v, w\}$ and non-zero ray $a$ satisfy $d_{\text{ray}}^2(u, a) + d_{\text{ray}}^2(v, a) + d_{\text{ray}}^2(w, a) = 2$ (`frame_raySinSq_sum_eq_two`, `anchor_frame_raySinSq_sum_eq_two`). Double-summing over two orthogonal 3-frames $\{u, v, w\}$ and $\{a_1, a_2, a_3\}$ yields the two-partner anchor proximity inequality $d_{\text{ray}}^2(w, a_3) \le d_{\text{ray}}^2(u, a_1) + d_{\text{ray}}^2(v, a_2)$ (`frame_third_raySinSq_le_add_of_ortho_anchors`) and the fixed-anchor frame isolation obstruction $\eta \le d_{\text{ray}}^2(u, a_1) + d_{\text{ray}}^2(v, a_2)$ whenever $d_{\text{ray}}^2(w, a_3) \ge \eta$ (`fixed_anchor_frame_isolation_obstruction`). For $w_{111} = (1, 1, 1)^T$, every single-frame partner $u \perp w_{111}$ has $d_{\text{ray}}^2(u, a) \ge 1/3$ from all 9 tomography anchors $a \in T_9$ (`witness111_raySinSq_nineAnchors_le_two_thirds`, `ortho_witness111_raySinSq_nineAnchors_ge_one_third`, `frame_witness111_partners_isolated_from_nineAnchors`), whereas chaining the 2-frame meridian antisymmetry $g(w_{111}) = -g(w_{-211})$ with the orthogonal 3-frame $(w_{-211}, p_{120}, p_{2,-1,5})$ (`probe_120`, `probe_2m15`, `isFrame_witness_neg211_probe120_probe2m15`) expresses $g(w_{111}) = g(p_{120}) + g(p_{2,-1,5})$ inside $B_{1/5}(T_9)$ with $d_{\text{ray}}^2(p_{120}, e_{12}) = 1/10$ and $d_{\text{ray}}^2(p_{2,-1,5}, e_3) = 1/6$ (`residual_witness111_eq_sum_in_fifth_ball`, `residual_witness111_abs_le_two_eps_of_fifth_ball`, `residual_witness111_eq_zero_of_fifth_ball`), while any single frame through $w_{-211}$ satisfies $1/4 \le d_{\text{ray}}^2(u, e_{12}) + d_{\text{ray}}^2(v, e_3)$ and cannot have both partners within $< 1/8$ (`witness_neg211_isolation_one_eighth`). Furthermore, perturbed two-frame chains through $w_{111}$ and $w_{-211}$ near `bisector_23_neg` bounce back toward $w_{111}$ (`perturbed_witness111_neg211_bounce_back`), and for the generic ray $w_{123} = (1, 2, 3)^T$ (`witness_123`), every $u \in w_{123}^\perp \setminus \{0\}$ and both partners in any frame through $w_{123}$ are isolated from all 9 anchors by $\ge 1/14$ and from all 6 bisectors by $\ge 1/28$ (`ortho_witness123_raySinSq_nine_and_six_ge`, `frame_witness123_partners_isolated_from_nine_and_six`).
       - **Meridian-step characterization of uniform ray continuity and conditional `TFQ-1057` closures**: Defining `HasUniformMeridianStepModulus` and `HasDenseUniformModulusFromPointwise f : Prop := IsPointwiseRayContinuous f → HasUniformMeridianStepModulus f`, uniform projective ray continuity `IsUniformlyRayContinuous f` for any scale-invariant ray function is equivalent to having a uniform meridian-step modulus across all anchors $a \in \mathbb{Q}(i)^3 \setminus \{0\}$ and orthogonal tangent steps $y \in a^\perp \setminus \{0\}$ (`eq_of_raySinSq_eq_zero`, `hasUniformMeridianStepModulus_of_isUniformlyRayContinuous`, `isUniformlyRayContinuous_of_hasUniformMeridianStepModulus`, `isUniformlyRayContinuous_iff_hasUniformMeridianStepModulus`, `hasUniformMeridianStepModulus_iff_equatorial_kelvin_modulus`). Together with `HasBoundedAnchorAmplificationOn`, `HasBoundedAnchorAmplification`, and pointwise ray continuity of the Born residual (`isPointwiseRayContinuousAt_quadRay`, `isPointwiseRayContinuousAt_sub`, `isPointwiseRayContinuousAt_residual`, `isPointwiseRayContinuous_residual`), the conditional vanishing, Born uniqueness, witness inhabitation, and necessary-and-sufficient equivalence theorems (`exists_anchor_neighborhood_bound_of_pointwiseRayContinuous`, `zero_of_pointwise_and_bounded_anchor_amplification_on`, `zero_of_pointwise_and_bounded_anchor_amplification`, `born_from_pointwise_and_bounded_anchor_amplification_on`, `born_from_pointwise_and_bounded_anchor_amplification`, `born_density_matrix_of_pointwise_and_bounded_anchor_amplification`, `born_from_pointwise_and_dense_uniform_modulus`, `hasBoundedAnchorAmplificationOn_zero`, `hasBoundedAnchorAmplificationOn_residual_of_uniformlyRayContinuous`, `uniformlyRayContinuous_iff_pointwise_and_bounded_anchor_amplification`, `hasDenseUniformModulusFromPointwise_quadRay`, `uniformlyRayContinuous_iff_pointwise_and_dense_uniform_modulus`) isolate the exact amplification/meridian-step modulus bridge needed to close `TFQ-1057`.

8. **Pairwise-orthogonal Kochen–Specker certificate (`ksFiniteScenario`) and 4-tier operational non-contextuality bridge (`Section 8`):**
   - **15-ray full tomography-bisector scenario (`fifteenAnchorBisectorScenario`):** the 15 fixed rays `fifteenAnchorBisectorList` and 7 tomography frames `sevenTomographyFramesList` still admit an explicit $\{0,1\}$-valued deterministic scenario valuation (`tomoPositiveXAnchorVal`, `fifteenAnchorBisectorScenario_admits_zero_one`).
   - **108-frame Kochen–Specker scenario (`ksFiniteScenario`):** formalizes an explicit `FiniteFrameScenario` with `ksRaysList := ksBoxRaysList ++ frameRays ksFramesList` combining the 49 primitive integer box rays in $[-2, 2]^3$ with all completing rays of the 108 pairwise-orthogonal 3-frames in `ksFramesList` (`ksRaysList_nonZero`, `ksFramesList_valid`, `ksFramesList_in_rays`) on which no $\{0,1\}$-valued scenario valuation exists (`no_zero_one_scenarioValuation_ksFiniteScenario`), while `ksFiniteScenario` still admits both the nonquadratic rational valuation `exoticQi3` (`ksFiniteScenario_admits_exoticQi3`) and every operator-level `EffectValuation` (`ksFiniteScenario_admits_effectValuation`), separating 9-ray tomography from Kochen–Specker non-colourability (`tomography_vs_ks_scenario_separation`).
   - **4-tier operational non-contextuality bridge (`tfq0307_operational_noncontextuality_four_tier_bridge`):** unites in one kernel-checked conjunction: Tier 1 (`{0,1}` finite-scenario `ksFiniteScenario` and global $\mathbb{Q}(i)^3$ Kochen–Specker refutation), Tier 2 (`[0,1] \cap \mathbb{Q}` nonquadratic `exoticQi3` inhabitation on `ksFiniteScenario` and globally on $\mathbb{Q}(i)^3$), Tier 3 (operator-level `EffectValuation (HermitianCarrier.space 3)` algebraic Born representation `effectValuation_rankOne_eq_quadRay` and elimination of `exoticQi3`), and Tier 4 (analytic `TFQ-1056`/`TFQ-1057` uniform ray-continuity equivalence `uniformlyRayContinuous_iff_pointwise_and_bounded_anchor_amplification` and density-matrix completion `born_density_matrix_of_pointwise_and_bounded_anchor_amplification`).

9. **Vacuity anatomy of `HasBoundedAnchorAmplificationOn`, 15-plane antisymmetry, collar confinement, and radial-scale meridian amplification (`Section 9`):**
   - **Logical and vacuity anatomy (`Subsection 9A`):** for any pointwise ray-continuous function $g$, `HasBoundedAnchorAmplificationOn g anchors x` is equivalent to $g(x) = 0$ (`hasBoundedAnchorAmplificationOn_iff_zero_of_pointwise`), whereas any bounded function that is discontinuous at an anchor satisfies `HasBoundedAnchorAmplificationOn` vacuously (`hasBoundedAnchorAmplificationOn_of_bounded_and_discontinuous_at_anchor`), instantiated on `s3_leadAll` via the Chinese Remainder sequence `crtApproachE1` (`crtApproachE1_discontinuity_gap_at_tomo_e1`, `not_isPointwiseRayContinuousAt_s3_leadAll_tomo_e1`, `s3_leadAll_hasBoundedAnchorAmplificationOn_nineAnchors`, `s3_leadAll_hasBoundedAnchorAmplification`).
   - **15-plane antisymmetry and collar confinement (`Subsection 9B`):** every zero-weight residual vanishing on the 9 anchors vanishes on all 15 anchor-bisector rays (`fifteenAnchorBisector_zero_of_zeroWeight_and_nine`) and satisfies $g(u) + g(v) = 0$ on every orthogonal pair in each of the 15 planes $p^\perp$ (`fifteen_plane_ortho_antisymmetry`); any single orthogonal frame with one ray in an anchor collar forces the other two rays into the complementary planes (`one_step_collar_confinement_of_anchor_frame`), and any fixed finite probe list is blind to sufficiently thin anchor collars (`finite_ray_list_collar_blindness`).
   - **Scale-invariant radial transport and linear chain amplification (`Subsection 9C`):** formalizes scale-invariant meridian step transport (`anchor_meridian_radial_scale_transport`, `radialScaleFactor`, `radialScale_meridian_step_raySinSq_lt`) and the linear amplification bound $|g(x) - g(v_0)| \le k \varepsilon$ along any $k$-step chain with step drift $\le \varepsilon$ (`ChainStepBounded`, `meridian_chain_linear_amplification_bound`).

10. **Projective ray-distance quadratic triangle inequality, $k(\delta) \to \infty$ collar step-count no-go, and sublinear vs. $1/k$ chain-drift dichotomy (`Section 10`):**
    - **Meridian-Kelvin step bound and quadratic triangle inequality (`Subsection 10A`):** establishes `raySinSq (a + y) (a - y) = 4 \|a\|^2 \|y\|^2 / (\|a\|^2 + \|y\|^2)^2` (`anchorMeridianStep_sub_raySinSq_eq_four_mul`), `raySinSq (anchorMeridianOrtho a y) y <= 4 * raySinSq (a + y) a` (`anchorMeridianOrtho_raySinSq_le_four_mul`), and the projective ray-distance quadratic triangle inequality `raySinSq u w <= 2 * (raySinSq u v + raySinSq v w)` (`raySinSq_le_two_mul_add`), yielding the endpoint reach bound `raySinSq (steps.getLastD v₀) v₀ <= 2^(K₀ + 1) * s` for any chain of length $\le K_0$ with angular step $\le s$ (`ChainAngularStepBounded`, `chain_raySinSq_endpoint_le`).
    - **$k(\delta) \to \infty$ step-count scaling no-go:** no uniform step bound $K_0$ can reach a target ray $x$ with $\text{raySinSq}(x, v_0) > 0$ via $\delta$-collar meridian-Kelvin chains once $\delta < \text{raySinSq}(x, v_0) / (4 \cdot 2^{K_0 + 1})$ (`no_uniform_step_bound_for_delta_collar_meridian_chains`), instantiated explicitly for `witness_111` from `nineAnchorsList` (`witness111_no_uniform_step_meridian_chain_from_nineAnchors`) and for `witness_123` from `fifteenAnchorBisectorList` (`witness123_no_uniform_step_meridian_chain_from_fifteenAnchorBisector`).
    - **Sublinear vs. $1/k$ chain-drift dichotomy (`Subsection 10B`):** defines `HasSublinearChainDriftFrom g v₀ x` (existence for every $\eta > 0$ of a chain from $v_0$ to $x$ whose total step-drift budget $k \varepsilon < \eta$) and shows that `HasSublinearChainDriftFrom g v₀ x` forces $g(x) = 0$ when $g(v_0) = 0$ (`zero_of_hasSublinearChainDriftFrom`, `zero_of_hasSublinearChainDriftFromAnchors`), whereas step error $\varepsilon_k = \Delta / k$ along a $k$-step chain (`linearDriftChain`) maintains a constant endpoint gap $\Delta > 0$ for all $k \ge 1$ (`linearDriftChain_constant_gap_of_inv_k_step`, `sublinear_vs_inv_k_chain_drift_dichotomy`).

11. **One-sided residual cancellation, signed meridian frame cancellation vs. collar-probe isolation, and constructive quartic ray counterexample (`Section 11`):**
    - **One-sided zero-weight residuals (`Subsection 11A`):** any nonnegative or nonpositive zero-weight frame function vanishes identically via 3-frame sum cancellation (`zero_of_nonneg_zeroWeightFrameFunction`, `zero_of_nonpos_zeroWeightFrameFunction`, `hasSublinearChainDriftFrom_of_nonneg_zeroWeightFrameFunction`), so any frame function $f$ whose tomography residual is one-sided ($f \ge \text{quadRay}(\text{tomographyForm}(f))$ or $\le$) equals `quadRay (tomographyForm f)` with no continuity hypothesis (`quadRay_eq_of_one_sided_residual_nonneg`).
    - **Signed meridian cancellation vs. fixed-anchor equatorial isolation (`Subsection 11B`):** opposite-sign planar meridian steps cancel when their equatorial partners coincide (`two_step_planar_canceled_meridian_drift_eq_zero`), and three meridian steps whose equatorial partners form an orthogonal 3-frame cancel by zero-weight frame additivity (`three_step_frame_canceled_meridian_drift_eq_zero`), motivating `HasBoundedUncanceledChainDriftFrom` (`zero_and_hasSublinearChainDriftFrom_of_boundedUncanceledChainDrift`); however, two rays within `< 1/5` of the same anchor cannot be orthogonal (`collar_probes_not_ortho_of_raySinSq_anchors_lt`), and `witness_123 = (1, 2, 3)` has $\text{raySinSq} \ge 1/28$ from all 15 fixed anchor/bisector equators so no fixed-anchor meridian step can reach `witness_123` (`witness123_raySinSq_fifteen_equators_ge_one_twentyeighth`, `no_fixed_anchor_meridian_step_reaches_witness123`).
    - **Constructive pointwise-continuous non-quadratic ray profile (`Subsection 11C`):** `quarticRayProfile u := (raySinSq u tomo_e1) ^ 2` is scale-invariant, bounded in $[0, 1]$ with `quarticRayProfile tomo_e1 = 0` and `quarticRayProfile tomo_e2 = 1` (`quarticRayProfile_bounds`), uniformly and pointwise ray-continuous everywhere (`quarticRayProfile_isUniformlyRayContinuous`, `quarticRayProfile_isPointwiseRayContinuous`), non-quadratic (`quarticRayProfile_not_quadratic`), has nonzero meridian defect (`quarticRayProfile_meridian_defect_ne_zero`), and exhibits $\Theta(1/k)$ per-step drift in $[1/k, 16/k]$ ($\le 16/k$ with lower bound $1/k \le \varepsilon$) along the $k$-step meridian grid `meridianGridRay k j = (k - j, j, 0)` while maintaining constant terminal gap $1$ (`meridianGridRay_quarticRayProfile_step_drift_le`, `tfq1057_sublinear_drift_and_counterexample_dichotomy`).

12. **Moving-pole meridian-normal escape, Baire collar-oscillation pieces, 5-way signed residual equivalence, and signed cubic counterexample (`Section 12`):**
    - **Moving-pole escape vs. moving-frame equatorial dispersion (`Subsection 12A`):** allowing the pole $a$ to move reaches any non-collinear ray $x$ in one meridian step along the normal plane $(a \times x)^\perp$ (`moving_pole_meridian_step_reaches_any_ray`, `two_pole_meridian_normal_bridge`, `two_step_moving_planar_meridian_drift_eq_zero`, `three_step_moving_frame_meridian_drift_eq_zero`), but for any moving orthogonal 3-frame of poles `IsFrame p₁ p₂ p₃`, any equatorial rays $y_i \in p_i^\perp \setminus \{0\}$ ($i = 1, 2, 3$), and any nonzero reference ray $v$, $1 \le \text{raySinSq}(v, y_1) + \text{raySinSq}(v, y_2) + \text{raySinSq}(v, y_3)$ (`moving_frame_equatorial_dispersion_ge_one`), preventing all three equatorial rays $y_1, y_2, y_3$ from simultaneously lying within $\text{raySinSq} < 1/3$ of any reference ray $v$.
    - **Baire collar-oscillation pieces and 5-way signed equivalence (`Subsection 12B`):** defines `InCollarOscillationPiece g ε δ p` (oscillation $|g(u) - g(p)| \le \varepsilon$ on $\text{raySinSq}(u, p) < \delta$); pointwise ray continuity places every nonzero pole $p$ into `InCollarOscillationPiece g ε δ p` for some rational $\delta(p, \varepsilon) > 0$ (`exists_collarOscillationPiece_of_pointwiseRayContinuous`), so whenever pole $p$ lies in `InCollarOscillationPiece g ε δ p` ($\delta > 0$), every equatorial ray $y \in p^\perp \setminus \{0\}$ has a radially scaled meridian-Kelvin step `yc` around $p$ with $\text{raySinSq}(\text{anchorMeridianOrtho}(p, yc), y) < \delta$ and $|g(y) - g(\text{anchorMeridianOrtho}(p, yc))| \le \varepsilon$ (`meridian_step_drift_le_of_inCollarOscillationPiece`), and $|g(p)| \le 2\varepsilon$ whenever $|g| \le \varepsilon$ on $p^\perp$ (`abs_le_two_eps_of_zeroWeight_and_equatorial_band_bound`). Theorem `tfq1057_signed_residual_five_way_equivalence` unites the 5-way equivalence for any pointwise ray-continuous frame function $f$ on $\mathbb{Q}(i)^3$ (`IsFrameFunction f`, `IsPointwiseRayContinuous f`) with signed residual $g := \text{GaussianTomography.residual}(f)$: (1) $\forall a \in T_9, \forall x \ne 0, \exists R_0 \in \mathbb{Q}, \text{HasBoundedUncanceledChainDriftFrom}(g, R_0, a, x)$, (2) $\forall a \in T_9, \forall x \ne 0, \text{HasSublinearChainDriftFrom}(g, a, x)$, (3) $\exists A \in \mathbb{Q}, \text{HasBoundedAnchorAmplificationOn}(T_9, A, g)$, (4) $\forall x \ne 0, g(x) = 0$ (i.e., $f(x) = \text{quadRay}(\text{tomographyForm}(f))(x)$), and (5) `IsUniformlyRayContinuous f`.
    - **Constructive signed counterexamples evading `HasBoundedUncanceledChainDriftFrom` (`Subsection 12C`):** the 3-adic zero-weight residual `s3_leadAll` refutes `HasBoundedUncanceledChainDriftFrom` at `witness_111` by discontinuity (`not_hasBoundedUncanceledChainDriftFrom_s3_leadAll`), while `signedCubicProfile u := (raySinSq u tomo_e1) ^ 3 - (raySinSq u tomo_e2) ^ 3` is scale-invariant, bounded in $[-1, 1]$ with value $-1$ at `tomo_e1`, $1$ at `tomo_e2`, and $0$ on `tomo_e3`, `tomo_e12`, `bisector_12_neg`, and `witness_111` (`signedCubicProfile_bounds`), uniformly and pointwise ray-continuous everywhere (`signedCubicProfile_isUniformlyRayContinuous`, `signedCubicProfile_isPointwiseRayContinuous`), satisfies exact zero-weight 3-frame additivity on every orthogonal 3-frame sharing axis `tomo_e3` (`signedCubicProfile_frame_sum_eq_zero_of_shared_tomo_e3`), yet on the tilted frame `(witness_neg211, probe_120, probe_2m15)` has `signedCubicProfile probe_120 = 63 / 125` and nonzero 3-frame sum $1/3 \ne 0$ (`signedCubicProfile_off_axis_frame_defect`), and exhibits $\Theta(1/k)$ per-step drift in $[2/k, 48/k]$ ($\le 48/k$ with lower bound $2/k \le \varepsilon$) and constant terminal gap $2$ along `meridianGridRay k` (`meridianGridRay_signedCubicProfile_step_drift`, `tfq1057_moving_frame_baire_and_signed_counterexample_synthesis`).

## Phases 3–5 Continuum Shadow, Development, and 10-Stage Spine Synthesis

Across `fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean` (79 declarations), `fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean` (212 declarations), and `fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean` (50 declarations), the 9-module Gleason audit (`dag/derivations/evidence/lean_receipts/gleason_lean_audit.json`, 1,078 declarations total) formalizes the continuum interface and its exact boundaries:

1. **Continuum-Shadow Tomography Stability and Constructive Rayleigh Modulus (`fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean`):**
   - Exact fibre-constant descent (`fibreConstant_iff_factorsThroughOnRange`, `descendOnRange_spec`, `descendOnRange_unique`), $\varepsilon$-decoder collision bounds (`approxDecodes_collision_bound`), and 9-ray profile aliasing of `exoticQi3` with the maximally mixed state (`exoticQi3_aliases_maximallyMixed_on_witness_111`).
   - Quantitative 9-ray tomography stability: anchor perturbation $\le \varepsilon$ (`NineRayClose f g ε`) bounds the reconstructed Hermitian form coefficient difference by $27\varepsilon$ (`tomography_coeffNorm_sub_le`), trace difference by $3\varepsilon$ (`tomography_trace_error_le`), and uniform ray-probability difference by $27\varepsilon$ (`tomography_quadRay_error_le`).
   - Constructive Rayleigh-quotient continuity: `abs_quadRay_sub_le_sqrt`, `sq_quadRay_sub_le`, and the explicit rational modulus `rationalRayModulus B ε := if B ≤ 0 then 1 else ε² / (8 * B²)` (`isUniformlyRayContinuous_quadRay_constructive`).

2. **Arbitrary Complex States, All Dimensions, Sphere Compactness, and Infinite-Dimensional Tightness (`fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean`):**
   - **Part A (`d = 3` complex density-matrix approximation):** trace-normalized Gaussian-rational Gram states `factorizedState3 B` ($B B^* / \text{tr}(B B^*)$) are positive semidefinite of trace $1$ (`toMatrix_factorizedState3_posSemidef_and_trace_one`) and satisfy the uniform Born-probability approximation bound `|complexRayleigh (toMatrix (factorizedState3 B)) v - complexRayleigh ρC v| ≤ matEntryL1Norm (toMatrix (factorizedState3 B) - ρC)` on all nonzero $v \in \mathbb{C}^3$ (`factorizedState3_born_prob_error_le`, `complex_hermitian_unique_of_rayleigh_eq`).
   - **Part B (`d = 0, 1, 2` and `d >= 3` overlap compatibility):** vacuous/unit uniqueness for $d = 0, 1$ (`dim0_frameValuation_vacuously_unique`, `dim1_frameValuation_eq_one`), explicit $d = 2$ non-quadratic nonnegative frame counterexample `dim2AxisCounterexample` (`dim2AxisCounterexample_isNonnegFrameFunction2`, `dim2AxisCounterexample_not_quadratic`, `dim2_projection_measure_obstruction`), and $d \ge 3$ principal $3 \times 3$ submatrix overlap compatibility and polarization uniqueness (`compat_submatrix3D_overlap`, `eq_of_complexQuadFormD_eq`).
   - **Part C (`d = 3` continuum Piron subadditivity):** `nonneg_continuum_frameFunction_bounds`, `continuum_piron_subadditivity`, and `continuum_eq_zero_on_perp_of_pole_one`.
   - **Part D (`l^2(N)` tightness vs. basis escape):** finite-rank compression trace monotonicity and tail control under `IsTightState` (`tail_weight_le_of_tight`) vs. the rank-one basis escape sequence `basisEscapeState k` that has stage trace $1$ at $k+1$ yet vanishes on every fixed $N$-dimensional compression for $k \ge N$ (`basisEscapeState_escapes_to_zero_without_tightness`).
   - **Part F (`TFQ-1059` Real `S^2` and Complex `S^5` Compactness, Isotropic Deflation, and Spectral Ordering in `GleasonReal` / `GleasonComplex` namespaces):** continuity-free unit-sphere bounds $0 \le \inf \le W/3 \le \sup \le W$ (`sSup_sphere3_bounds_of_nonneg`, `sSup_sphereC_bounds_of_nonnegC`), compactness extremum attainment on $S^2 \subset \mathbb{R}^3$ and $S^5 \subset \mathbb{C}^3$ (`attainsExtrema_of_continuousOn_sphere3`, `attainsExtremaC_of_continuousOn_sphereC`), continuity-free orthogonal extrema reduction (`exists_min_perp_of_max_and_min`), continuity-free pure-state and axisymmetric mixed-state Gleason theorems (`pure_state_nonneg_gleason_real`, `axisymmetric_mixed_state_nonneg_gleason_real`, `pure_state_nonneg_gleason_complex`, `axisymmetric_mixed_state_nonneg_gleason_complex`), and general nonnegative triaxial spectral ordering $0 \le \lambda_3 \le \lambda_2 \le \lambda_1 \le W$ (`nonneg_gleason_real_of_continuousOn_sphere3`, `complex_eigenvalues_nonneg_and_ordered`).
   - **Part E (`TFQ-0307` / `TFQ-1059` / `TFQ-1060` $d \ge 3$ subspace restriction and basis replacement):** 3-slot orthonormal basis replacement (`isOrthonormalBasisD_replaceBasis3D`, `sum_replaceBasis3D_sub`), restriction of any $d$-dimensional frame function `IsFrameFunctionD F W` or `HasSubspace3FrameAdditivityD F` to a 3D frame function `IsFrameFunctionC (restrict3D F e₁ e₂ e₃)` (`isFrameFunctionC_restrict3D_of_basis`, `isFrameFunctionC_restrict3D`), continuous 3D-subspace Gleason representation (`gleason_subspace3D_of_continuousD`, `gleason_basis3D_of_continuousD`), continuity-free pure-state 3D-subspace Born rule (`pure_state_nonneg_gleason_subspace3D`, `pure_state_nonneg_gleason_basis3D`), and basis-independent $d \times d$ Rayleigh trace identity (`sum_complexRayleighD_of_isOrthonormalBasisD`, `isFrameFunctionD_complexRayleighD`).

3. **Stages 9–10 Synthesis (`fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean`):**
   - **Stage 9 (`continuum_tfq0307_operational_born_synthesis`):** embeds the finite $\mathbb{Q}(i)^3$ no-colouring obstruction into $\mathbb{C}^3$ (`no_zero_one_continuum_frameFunctionC`) and every $d \ge 3$ (`no_zero_one_continuum_subspace3D`, `no_zero_one_continuum_frameFunctionD`), and unites it with the exact `EffectValuation` density-matrix bijection (`HermitianCarrier.state_valuation_correspondence`), the continuity-free pure-state 3D-subspace Born rule (`pure_state_nonneg_gleason_subspace3D`), and the continuous 3D-subspace Gleason representation (`gleason_subspace3D_of_continuousD`).
   - **Stage 10 (`five_node_gleason_and_born_spine_synthesis`):** combines `tfq1057_collar_chain_and_drift_synthesis`, `tfq1059_real_and_complex_sphere_spectral_synthesis`, and `continuum_tfq0307_operational_born_synthesis` across all finite Hilbert dimensions $d \ge 3$.

## Summary of the Five-Part Continuum Price Boundary (Gleason Spine Freeze)

The 9-module Lean 4 Gleason spine (`1,078` declarations) separates what finite exact mathematics resolves with zero continuum price from the 5 explicit continuum prices required for the continuum Gleason–Born regime:

- **Finite mathematics resolved with zero continuum price:**
  1. Operator-level `EffectValuation` additivity over $\mathbb{Q}$ and $\mathbb{Q}(i)$ yields a unique trace-1 density matrix (`HermitianCarrier.state_valuation_correspondence`, `effectValuation_rankOne_eq_quadRay`) and eliminates `exoticQi3` and all prime-indexed residuals $\text{sp}_p$ without topology (`no_effectValuation_induces_exoticQi3`, `no_effectValuation_induces_sp`).
  2. Nine-ray Hermitian tomography and orthogonal parallelogram rigidity (`signed_rigidity_of_orthoParallelogramZero_residual`, `tomography_quadRay_error_le`), plus continuity-free pure-state, axisymmetric, and one-sided residual Born rigidity (`pure_state_nonneg_gleason_complex`, `axisymmetric_mixed_state_nonneg_gleason_complex`, `quadRay_eq_of_one_sided_residual_nonneg`).
  3. Pairwise-orthogonal Kochen–Specker $\{0,1\}$ non-colourability on the 49-ray `NoColouring` set (`no_zero_one_frame_function`), the 108-frame finite scenario `ksFiniteScenario` over the 49 box rays and their frame completions (`no_zero_one_scenarioValuation_ksFiniteScenario`), and $\mathbb{C}^d$ for all $d \ge 3$ (`no_zero_one_continuum_frameFunctionD`).
  4. Refutation of unrestricted rational ray-only Gleason over $\mathbb{Q}^3$ (`exotic_frame_function`) and $\mathbb{Q}(i)^3$ (`exoticQi3_isNonnegFrameFunction`, `exoticQi3_not_quadratic`, `sp_isZeroWeightFrameFunction`).

- **The 5 explicit continuum prices paired with finite counterexamples:**
  1. **Uniform ray continuity and Cauchy/Dedekind completion (`TFQ-1056` / `TFQ-1060`):** `IsUniformlyRayContinuous` + $\mathbb{R}/\mathbb{C}$ completion (`born_density_matrix_of_uniformlyRayContinuous`, `isUniformlyRayContinuous_quadRay_constructive`, `factorizedState3_born_prob_error_le`) vs. $p$-adic norm-parity residuals (`exoticQi3`, `sp p`, `s3_leadAll`) that alias the maximally mixed state on the 9 tomography anchors (`exoticQi3_aliases_maximallyMixed_on_witness_111`).
  2. **Sphere compactness and extremum attainment on $S^2$ and $S^5$ (`TFQ-1059`):** `AttainsExtrema` / `AttainsExtremaC` from `ContinuousOn` on the compact unit spheres `sphere3` and `sphereC` (`attainsExtrema_of_continuousOn_sphere3`, `nonneg_gleason_real_of_continuousOn_sphere3`, `attainsExtremaC_of_continuousOn_sphereC`, `complex_eigenvalues_nonneg_and_ordered`, `tfq1059_real_and_complex_sphere_spectral_synthesis`) vs. rational near-maximizer sequences approaching an irrational locus without attaining a rational maximum (`moving_rational_near_maximizer_no_rational_maximizer`).
  3. **Pointwise-to-uniform continuity / Baire category / sublinear chain-drift modulus (`TFQ-1057`):** `tfq1057_signed_residual_five_way_equivalence` and Baire collar-oscillation pieces (`InCollarOscillationPiece`) vs. $k(\delta) \to \infty$ $\delta$-collar meridian step-count scaling (`no_uniform_step_bound_for_delta_collar_meridian_chains`), moving-frame equatorial dispersion $\ge 1$ (`moving_frame_equatorial_dispersion_ge_one`), and the 4 constructive partial-frame counterexample families (`linearDriftChain`, `dedekindRayCut`, `quarticRayProfile`, `signedCubicProfile`) plus `s3_leadAll`.
  4. **Dimension $d \ge 3$ three-dimensional subspace overlap vs. $d = 2$ qubit decoupling (`TFQ-0307`):** 3D subspace restriction and basis replacement (`isFrameFunctionC_restrict3D_of_basis`, `compat_submatrix3D_overlap`, `gleason_subspace3D_of_continuousD`, `continuum_tfq0307_operational_born_synthesis`) vs. $d = 2$ orthogonal-pair decoupling (`dim2AxisCounterexample`, `dim2_projection_measure_obstruction`).
  5. **Infinite-dimensional $\ell^2(\mathbb{N})$ finite-rank tightness:** `IsTightState` tail-trace control (`tail_weight_le_of_tight`) vs. finitely additive rank-one basis escape (`basisEscapeState_escapes_to_zero_without_tightness`).



