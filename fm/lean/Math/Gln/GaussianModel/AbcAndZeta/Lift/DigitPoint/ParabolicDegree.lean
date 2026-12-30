import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.JetCurve
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.CenteredPoint.HarderNarasimhanFibres
import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.Basic
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP
  DigitProfile ParabolicBundle Filter FastGrowingBounds FiltrationCone
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {F : Type} [Field F] {κ ι : Type} [Fintype κ] [Fintype ι]
  {P : SpectralMeasure.PolynomialCoords κ} {n : ℕ} {l l' : ℝ} {a C : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {s : OnePoint (𝓞 F)} {b : ℝ} {T w : ℝ≥0}

namespace ModP.SpectralMeasure.PolynomialCoords

variable (P s W) in
abbrev randomTaylorCoeffs : SampleSpace → κ → 𝓞 F := P.chart s ∘ W

omit [Fintype κ] in
theorem residuesAt_chart_comp (k : Stage F) {α : Type} (w : α → κ → 𝓞 F) :
    residuesAt k (P.chart s ∘ w) = P.chart (s.map (k.2.toZModPow k.1)) ∘ residuesAt k w :=
  funext fun o => P.map_chart (w o) (k.2.toZModPow k.1) s

theorem exists_hasSmallGaps (pos : 0 < l) (inside : ∀ x, (a x).IsSupportedIn n l l') :
    ∃ r ≠ (0 : ℝ≥0), P.HasSmallGaps (r • a) := by
  obtain ⟨M, le⟩ := exists_le_smul_one a
  obtain ⟨r, r_pos, lt⟩ := exists_pos_mul_lt pos M
  lift r to ℝ≥0 using r_pos.le
  refine ⟨r, mod_cast r_pos.ne', fun i j μ hμ => le_add_of_nonneg_of_le (by positivity) ?_⟩
  obtain zero | ne := eq_or_ne (a (P.lower i) j μ) 0
  · simpa [zero] using hμ.le
  · calc _ ≤ r * (M * 1 : ℝ) := mul_le_mul_right (le _ j μ) r
      _ ≤ μ := by linarith [(inside _ ne).2.1]

theorem HasLocalParabolicDegreeGE.mono {b'} (h : P.HasLocalParabolicDegreeGE a C b) (le : b' ≤ b) :
    P.HasLocalParabolicDegreeGE a C b' :=
  let ⟨C', D, split, small, decreasing, le'⟩ := h
  ⟨C', D, split, small, decreasing, le.trans le'⟩

variable (P) in
abbrev flagProfile (ω : κ → DigitProfile) (x : κ) : DigitProfile := (P.order (P.rev x) : ℝ≥0) • ω x

variable (T) in
theorem hasLocalParabolicDegreeGE_flagProfile {ω : κ → DigitProfile}
    (step : ∀ i, ω (P.lower i) = ω (P.upper i)) :
    P.HasLocalParabolicDegreeGE a (P.flagProfile ω)
      (profileInner a (P.flagProfile (ω · ⊓ onAllDigits (.ramp T))) +
      profileInner a (P.flagProfile (ω · |>.excessOver (.ramp T)) ∘ P.rev)) := by
  have drop := P.order_rev_lower
  set low := P.flagProfile (ω · ⊓ onAllDigits (.ramp T))
  set high := P.flagProfile (ω · |>.excessOver (.ramp T))
  have split : P.flagProfile ω = low + high := by
    ext x j μ : 3
    simp [low, high, ← mul_add, add_comm (min _ _), tsub_add_min]
  have gaps : P.HasSmallGaps low := fun i j μ pos => by
    simp [low, drop, step, add_mul, Profile.ramp, pos.le]
  have decreasing : P.IsDecreasing high := fun i j μ => by simp [high, drop, step, add_mul]
  exact ⟨low, high, split, gaps, decreasing, le_rfl⟩

theorem orbitDegreeBound_eq {ω : κ → DigitProfile} (same : ∀ x, ω (P.rev x) = ω x)
    (eq : ∀ x j μ, a x j μ ≠ 0 → (ω x j μ : ℝ) = μ) : P.orbitDegreeBound a =
      profileInner a (P.flagProfile ω) - profileInner a (P.flagProfile ω ∘ P.rev) := by
  simp [orbitDegreeBound, profileInner, logInner_smul_right, logInner_eq_lebesgueWeight (eq _),
    same, sub_mul]

open CenteredFamily JetFlag in
theorem exists_leAlong_harderNarasimhanFibre [DecidableEq κ] {K Θ : Type} [Field K] [Fintype Θ]
    [Nonempty Θ] {p : ℕ} [Fact p.Prime] {G : GaussianModel K} [G.IsModP p] {S : SpectralMeasure G p}
    [NeZero n] (interlaced : ∀ i, Interlaced (a (P.lower i)) (a (P.upper i)))
    (ha : ∀ x, S.IsInRange n (a x)) {ν : ι ↪ OnePoint K} {s C b z : ι → _}
    (nodes : ∀ i, ν i = pointModP K (s i))
    (touches : ∀ i, P.HasLocalParabolicDegreeGE a (C i) (b i))
    (hC : ∀ i x, S.IsInRange n (C i x)) {w : Θ → κ → ZMod (p ^ n)}
    (absorbs : ∀ i, LeAlong (P.chart (s i) ∘ w) (S.piFiltration n (C i)) (z i)) (t) :
    ∃ m, LeAlong (P.chart t ∘ w) m
        (S.scale⁻¹ • harderNarasimhanFibre ν (S.scale • z ·) (pointModP K t)) ∧
      ∑ i, b i - P.orbitDegreeBound a ≤ ⟪S.piFiltration n a, m⟫ ∧
        ‖m‖ ≤ ∑ i, ‖S.piFiltration n (C i)‖ := by
  let x (i) := P.familyAt S (S.scale • C i) (s i)
  let value := harderNarasimhanFibre ν x (pointModP K t)
  let g := S.scale⁻¹ • value
  have scaled (i) : LeAlong w (x i) (S.scale • z i) :=
    .comap_left (by simpa only [piFiltration_smul] using! (absorbs i).smul _) _ _ rfl
  have fibres : LeAlong w g (S.scale⁻¹ • harderNarasimhanFibre ν (S.scale • z ·) (pointModP K t)) :=
    .smul (.harderNarasimhanFibre _ _ scaled) _
  have degree : S.scale * (∑ i, b i - P.orbitDegreeBound a) ≤ ⟪P.familyAt S a t, value⟫ :=
    le_inner_familyAt_harderNarasimhanFibre interlaced ha nodes touches hC t
  have short := calc ‖value‖
    _ ≤ ‖harderNarasimhanFiltration₂ ν x‖ := LimitBundleFiltration.norm_fibre_le ..
    _ ≤ ∑ i, ‖x i‖ := norm_harderNarasimhanFiltration₂_le ..
    _ = S.scale * ∑ i, ‖S.piFiltration n (C i)‖ := by
        simp [x, Finset.mul_sum, piFiltration_smul, EuclideanCone.norm_smul]
  let c : (κ → _) →+ κ → _ := (P.chart t).toAddMonoidHom
  have onto : IsBalanced c := .of_bijective (P.chart t).bijective
  refine ⟨g.map c onto, fibres.map_left c onto, ?_, ?_⟩
  · calc ∑ i, b i - P.orbitDegreeBound a
      _ = S.scale⁻¹ * (S.scale * (∑ i, b i - P.orbitDegreeBound a)) := by simp [NeZero.ne]
      _ ≤ S.scale⁻¹ * ⟪P.familyAt S a t, value⟫ := by grw [degree]
      _ = ⟪g, P.familyAt S a t⟫ := by rw [EuclideanCone.inner_smul_left, inner_comm]
      _ ≤ ⟪g.map c onto, S.piFiltration n a⟫ := g.inner_comap_le_inner_map ..
      _ = ⟪S.piFiltration n a, g.map c onto⟫ := inner_comm ..
  · calc ‖g.map c onto‖
      _ ≤ ‖g‖ := IsConeEmbedding.norm_nearest_le ..
      _ = S.scale⁻¹ * ‖value‖ := EuclideanCone.norm_smul ..
      _ ≤ S.scale⁻¹ * (S.scale * ∑ i, ‖S.piFiltration n (C i)‖) := by grw [short]
      _ = ∑ i, ‖S.piFiltration n (C i)‖ := by simp [NeZero.ne]

end ModP.SpectralMeasure.PolynomialCoords

namespace FiltrationCone

open SpectralMeasure PolynomialCoords

variable [NumberField F] {A : FiltrationCone F} {y : A}

omit [Field F] [NumberField F] in
theorem sqrt_profileInner_smul : √(profileInner (w • a) (w • a)) = w * √(profileInner a a) := by
  rw [profileInner_smul_right, profileInner_comm, profileInner_smul_right, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self w.coe_nonneg]

variable (A P a W) in
def taylorNormLoss : ℝ := ⨆ v : 𝓞 F, √(A.normLoss a (P.randomTaylorCoeffs W v))

theorem sqrt_normLoss_le_taylorNormLoss (v : 𝓞 F) :
    √(A.normLoss a (P.randomTaylorCoeffs W v)) ≤ A.taylorNormLoss P a W :=
  le_ciSup (f := fun v : 𝓞 F => √(A.normLoss a (P.randomTaylorCoeffs W v))) ⟨√(profileInner a a),
    Set.forall_mem_range.2 fun _ => by grw [normLoss, ← sq_nonneg, sub_zero]⟩ v

variable (P a W s y b) in
def IsLocalDegreeCondition : Prop := IsCentered y ∧
  ∃ C ξ, (∀ x, (C x).IsCompactlySupported) ∧ A.AbsorbsTranslation C (P.randomTaylorCoeffs W s) ξ ∧
    P.HasLocalParabolicDegreeGE a C
      (b + √(profileInner a a) * dist (A.reduce y) ξ + A.taylorNormLoss P a W * √(profileInner C C))

theorem IsLocalDegreeCondition.of_dist_le {y' b'} [IsCentered y']
    (h : IsLocalDegreeCondition P a W s b y)
    (le : b' + √(profileInner a a) * dist y' y ≤ b) : IsLocalDegreeCondition P a W s b' y' := by
  obtain ⟨-, C, ξ, compact, absorbs, touches⟩ := h
  refine ⟨‹_›, C, ξ, compact, absorbs, touches.mono ?_⟩
  grw [← le, dist_triangle _ (A.reduce y), A.isConeEmbedding_reduce.isometry.dist_eq, mul_add,
    ← add_assoc]

variable [DecidableEq κ]

theorem eventually_exists_leAlong_harderNarasimhanFibre {Θ : Type} [Fintype Θ] [Nonempty Θ]
    {w : Θ → κ → 𝓞 F} {node : ι → OnePoint (𝓞 F)}
    {ν : ∀ k : Stage F, ι ↪ OnePoint (AlgebraicClosure (ZMod k.2.p))} {C : ι → κ → DigitProfile}
    {b : ι → ℝ} {z : ι → ∀ _, CenteredFamily ..} (compact : ∀ x, (a x).IsCompactlySupported)
    (interlaced : ∀ i, Interlaced (a (P.lower i)) (a (P.upper i)))
    (reduced : ∀ᶠ k in stageUltrafilter F, ∀ i, ν k i = (node i).map k.2.toResidue)
    (bounded : ∀ i x, (C i x).IsCompactlySupported)
    (touches : ∀ i, P.HasLocalParabolicDegreeGE a (C i) (b i))
    (absorbs : ∀ i k, LeAlong (residuesAt k (P.chart (node i) ∘ w))
      (A.digitFiltrationModP k (C i)) (z i k))
    (u : 𝓞 F) :
    ∀ᶠ k in stageUltrafilter F, ∃ m, LeAlong (residuesAt k (P.chart u ∘ w)) m
        ((dyadicScale k.1)⁻¹ • harderNarasimhanFibre (ν k) (dyadicScale k.1 • z · k) (k.2.toResidue u)) ∧
      ∑ i, b i - P.orbitDegreeBound a ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧
        ‖m‖ ≤ ∑ i, √(profileInner (C i) (C i)) := by
  filter_upwards [eventually_all.2 fun i => A.eventually_norm_sum_eq (bounded i), reduced,
    eventually_all.2 fun i => A.eventually_isInRange (bounded i), A.eventually_isInRange compact,
    eventually_le_depth F 1] with k norm_eq node_eq hC ha deep
  have : NeZero k.1 := ⟨Nat.one_le_iff_ne_zero.1 deep⟩
  let ρ := OnePoint.map (k.2.toZModPow k.1)
  have point_eq (s) : JetFlag.pointModP _ (ρ s) = s.map k.2.toResidue :=
    k.2.pointModP_map_toZModPow this.ne s
  have nodes (i) : ν k i = JetFlag.pointModP _ (ρ (node i)) := by rw [node_eq, point_eq]
  have taylor (i) :
      LeAlong (P.chart (ρ (node i)) ∘ residuesAt k w) (A.digitFiltrationModP k (C i)) (z i k) :=
    residuesAt_chart_comp k w ▸ absorbs i k
  obtain ⟨m, absorbed, large, short⟩ :=
    exists_leAlong_harderNarasimhanFibre interlaced ha nodes touches hC taylor (ρ u)
  refine ⟨m, ?_, large, short.trans_eq (Finset.sum_congr rfl fun i _ => norm_eq i)⟩
  simpa only [residuesAt_chart_comp, scale_spectralMeasure, point_eq] using! absorbed

variable (compact : ∀ x, (a x).IsCompactlySupported) (hW : IsLocal W)
include compact hW

theorem isLocalDegreeCondition_smul_digitPoint {r : ℝ≥0} (r_pos : 0 < r)
    (small : P.HasSmallGaps (r • a)) (t : ℝ≥0) : letI x := A.digitPoint a (P.randomTaylorCoeffs W s)
    IsLocalDegreeCondition P a W s (t * ‖x‖ ^ 2 - t ^ 2 * profileInner a a / (2 * r) -
      r * (A.taylorNormLoss P a W * √(profileInner a a))) (t • x) := by
  set x := A.digitPoint a (P.randomTaylorCoeffs W s)
  let τ := A.limitDigitFiltration a (P.randomTaylorCoeffs W s)
  have embeds := A.isConeEmbedding_reduce
  have absorbs : A.AbsorbsTranslation (r • a) (P.randomTaylorCoeffs W s) (r • τ) :=
    (A.absorbsTranslation_limitDigitFiltration compact (hW.comp _)).smul r
  have product : ⟪τ, A.reduce (t • x)⟫ = t * ‖x‖ ^ 2 := by
    rw [embeds.map_smul, EuclideanCone.inner_smul_right, A.inner_reduce_digitPoint]
  have short := calc ‖A.reduce (t • x)‖ ^ 2
    _ = t ^ 2 * ‖x‖ ^ 2 := by rw [embeds.norm_map, EuclideanCone.norm_smul, mul_pow]
    _ ≤ t ^ 2 * profileInner a a := by
        grw [A.norm_digitPoint_sq_le, A.norm_limitDigitFiltration_sq_le compact]
  let d := dist (A.reduce (t • x)) (r • τ)
  have near := calc d * √(profileInner a a)
    _ ≤ r * √(profileInner a a) ^ 2 - ⟪τ, A.reduce (t • x)⟫ +
          ‖A.reduce (t • x)‖ ^ 2 / (2 * r) :=
        dist_smul_mul_le (A.norm_limitDigitFiltration_le compact) _ r_pos
    _ ≤ r * profileInner a a - t * ‖x‖ ^ 2 + t ^ 2 * profileInner a a / (2 * r) := by
        grw [Real.sq_sqrt (profileInner_nonneg ..), product, short]
  set ε := A.taylorNormLoss P a W
  have degree : P.HasLocalParabolicDegreeGE a (r • a) (profileInner a (r • a)) :=
    small.hasLocalParabolicDegreeGE
  refine ⟨inferInstance, r • a, r • τ, fun i => (compact i).smul r, absorbs, degree.mono ?_⟩
  calc t * ‖x‖ ^ 2 - t ^ 2 * profileInner a a / (2 * r) - r * (ε * √(profileInner a a)) +
        √(profileInner a a) * d + ε * √(profileInner (r • a) (r • a))
    _ = t * ‖x‖ ^ 2 - t ^ 2 * profileInner a a / (2 * r) + d * √(profileInner a a) := by
        rw [sqrt_profileInner_smul]
        ring
    _ ≤ r * profileInner a a := by linarith only [near]
    _ = profileInner a (r • a) := by rw [profileInner_smul_right]

variable {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F} {u : 𝓞 F}
  (nodes : ∀ i, ν i = (node i).map (algebraMap _ F)) (off : ↑(u : F) ∉ Set.range ν)
  (interlaced : ∀ i, Interlaced (a (P.lower i)) (a (P.upper i)))
include nodes off interlaced

theorem le_inner_harderNarasimhanFibre {y : ι → A} {b : ι → ℝ}
    (test : ∀ i, IsLocalDegreeCondition P a W (node i) (b i) (y i)) :
    ∑ i, b i - P.orbitDegreeBound a ≤ ⟪A.digitPoint a (P.randomTaylorCoeffs W u),
    harderNarasimhanFibre ν y (u : F)⟫ := by
  choose centered C ξ bounded absorbs touches using test
  let ε := A.taylorNormLoss P a W
  let δ := ∑ i, dist (A.reduce (y i)) (ξ i)
  let r := ∑ i, √(profileInner (C i) (C i))
  let b' (i) :=
    b i + √(profileInner a a) * dist (A.reduce (y i)) (ξ i) + ε * √(profileInner (C i) (C i))
  have sum_eq : ∑ i, b' i = ∑ i, b i + √(profileInner a a) * δ + ε * r := by
    simp only [b', δ, r, Finset.sum_add_distrib, Finset.mul_sum]
  obtain ⟨I, families, reads : (W ∘ ofPattern I) ∘ pattern I = W⟩ :=
    ((eventually_all.2 absorbs).and hW.eventually_comp_pattern).exists
  choose z limit z_absorbs using families
  let w := W ∘ ofPattern I
  have hT : Uniform (pattern I) := uniform_pattern I
  obtain ⟨ν', reduced⟩ := exists_reduced_markedPoints nodes
  set y' := harderNarasimhanFibre ν y (u : F)
  have : IsCentered y' := isCentered_harderNarasimhanFibre off
  let z' (k : Stage F) :=
    (dyadicScale k.1)⁻¹ • harderNarasimhanFibre (ν' k) (dyadicScale k.1 • z · k) (k.2.toResidue u)
  have z'_apply (k) : z' k (pattern I) = (dyadicScale k.1)⁻¹ •
      harderNarasimhanFibre (ν' k) (dyadicScale k.1 • z · k (pattern I)) (k.2.toResidue u) := by
    simp only [z', CenteredFamily.nnreal_smul_apply,
      CenteredFamily.harderNarasimhanFibre_apply _ _ _ hT]
  obtain ⟨ζ, limit', near⟩ : ∃ ζ, Represents (z' · (pattern I)) ζ ∧ dist (A.reduce y') ζ ≤ δ := by
    simpa only [z'_apply] using exists_dist_reduce_harderNarasimhanFibre_le nodes off reduced y limit
  set d := P.orbitDegreeBound a
  set V := P.randomTaylorCoeffs W u
  let τ := A.limitDigitFiltration a V
  have at_stages : ∀ᶠ k in stageUltrafilter F, ∃ m,
      LeAlong (residuesAt k (P.chart u ∘ w)) m (z' k) ∧
      ∑ i, b' i - d ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧ ‖m‖ ≤ r :=
    eventually_exists_leAlong_harderNarasimhanFibre compact interlaced reduced bounded
      touches z_absorbs u
  have V_eq : (P.chart u ∘ w) ∘ pattern I = V := by rw [comp_assoc, reads]
  have descent : ∑ i, b' i - d ≤ ⟪τ, ζ⟫ + ε * r :=
    calc _ ≤ ⟪τ, ζ⟫ + √(A.normLoss a V) * r := by
          simpa only [V_eq] using A.le_inner_limitDigitFiltration compact hT limit' at_stages
      _ ≤ ⟪τ, ζ⟫ + ε * r := by grw [sqrt_normLoss_le_taylorNormLoss]
  have moved : ⟪τ, ζ⟫ ≤ ⟪A.digitPoint a V, y'⟫ + δ * √(profileInner a a) :=
    calc ⟪τ, ζ⟫ ≤ ⟪τ, A.reduce y'⟫ + δ * ‖τ‖ := by
          simpa only [inner_comm τ] using inner_le_inner_add_of_dist_le near τ
      _ ≤ _ := by
        grw [A.norm_limitDigitFiltration_le compact,
          A.inner_limitDigitFiltration_le_inner_digitPoint]
  linarith

end FiltrationCone
