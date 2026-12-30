import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Main
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FiltrationLiouville.UniformModel
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone RealFiltration MetricLattice
  CompleteMetricLattice ModP FiltrationCone DigitHeight.DigitWeight FastGrowingBounds
open scoped NNReal RealInnerProductSpace

theorem RealFiltration.IsBounded.inner_le {L : Type*} [CompleteMetricLattice L]
    {z : RealFiltration L} {R : ℝ} (bounded : z.IsBounded R) (w : RealFiltration L) :
    ⟪z, w⟫ ≤ R * (w.mean + 2 * relVal 0 w) := by
  have positive : ⟪z, w⟫ - ⟪z, w ⊓ 0⟫ ≤ ⟪const R, w⟫ - ⟪const R, w ⊓ 0⟫ :=
    monotone_inner_sub inf_le_left bounded.2
  have negative : ⟪const (-R), 0⟫ - ⟪const (-R), w ⊓ 0⟫ ≤ ⟪z, 0⟫ - ⟪z, w ⊓ 0⟫ :=
    monotone_inner_sub inf_le_right bounded.1
  rw [EuclideanCone.inner_zero_right, EuclideanCone.inner_zero_right] at negative
  simp only [inner_comm (const _), inner_const_right, relVal, val_eq_mean,
    mean_zero, inf_comm w] at *
  linarith

theorem RealFiltration.relVal_zero_le {L : Type*} [CompleteMetricLattice L] (unit : mass L = 1)
    (w : RealFiltration L) {c : ℝ} (hc : 0 ≤ c) :
    relVal 0 w ≤ c + √(relVal ⊤ (w.step (-c))) * ‖w‖ := by
  set S := w.step (-c)
  have le := calc -(c * 1)
    _ ≤ -(c * val S) := by grw [val_le_mass, unit]
    _ ≤ ⟪indicator S, w ⊓ 0⟫ := by
        simpa [indicator_bot, val_bot] using mul_sub_le_inner_indicator_sub bot_le
          (show S ≤ (w ⊓ 0).step (-c) by simp [S, step_inf, step_zero, hc])
    _ ≤ ⟪indicator ⊤, w ⊓ 0⟫ + √(relVal ⊤ S) * ‖w ⊓ 0‖ :=
        inner_le_inner_add_of_dist_le
          (by simp [dist_indicator_indicator, relVal_eq_dist, dist_comm]) _
    _ ≤ (w ⊓ 0).mean + √(relVal ⊤ S) * (‖w‖ + ‖(0 : RealFiltration L)‖) := by
        grw [inner_indicator_top, norm_inf_le]
  simp only [relVal, val_eq_mean, mean_zero, inf_comm w, EuclideanCone.norm_zero] at le ⊢
  linarith

theorem RealFiltration.le_relVal_step_of_dist_truncate_le {L : Type*} [CompleteMetricLattice L]
    (mass_eq : mass L = 1) {w : RealFiltration L} (centred : w.mean = 0) (unit : ‖w‖ = 1)
    (near : dist (w.truncate (2 ^ 20)) w ≤ 2⁻¹) :
    (2 ^ 23)⁻¹ ^ 2 ≤ relVal ⊤ (w.step (-(1 / 2 ^ 27))) := by
  set η := relVal ⊤ (w.step (-(1 / 2 ^ 27)))
  have spread : relVal 0 w ≤ 1 / 2 ^ 27 + √η := by
    grw [relVal_zero_le mass_eq w (c := 1 / 2 ^ 27) (by positivity), unit, mul_one]
  have large := calc (1 : ℝ) = ⟪w, w⟫ := by rw [inner_self, unit, one_pow]
    _ ≤ ⟪w.truncate (2 ^ 20), w⟫ + 2⁻¹ := by
        grw [inner_le_inner_add_of_dist_le (x := w.truncate _) near, unit, mul_one]
    _ ≤ 2 ^ 20 * (0 + 2 * (1 / 2 ^ 27 + √η)) + 2⁻¹ := by
        grw [(w.isBounded_truncate _).inner_le, centred, spread]
        norm_num
  exact (Real.le_sqrt' (by positivity)).1 (by linarith)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : DigitHeight.HeightScales F n}

theorem DigitHeight.HeightScales.DigitUniformTuple.dist_truncate_lt (G : S.DigitUniformTuple Unit) :
    letI T := G.point fun _ => low n 1
    dist T (T.truncate (2 ^ 20)) < 2⁻¹ :=
  calc _ ≤ 2 * (2 : ℝ≥0) * Real.exp (-8) := by
        refine (G.hasFullNorm_weight fun _ => low n 1).dist_truncate_le (l := 2⁻¹) (by norm_num)
          (fun _ => low_le_smul_window) ?_
        norm_num
    _ < 2⁻¹ := by
        grw [Real.exp_neg, ← Real.add_one_le_exp]
        norm_num

variable (S) in
theorem DigitHeight.HeightScales.eventually_hasStandardDigit :
    ∀ᶠ k in stageUltrafilter F, (S.spectralMeasure k).HasStandardDigit bandProfile 1 := by
  obtain ⟨G, -⟩ := S.exists_independent_mem_ball Unit (IsLocal.const ())
  let A (_ : Unit) := low n 1
  let G' := G.map .id (by simp)
  let T := G'.point A
  let ξ (k) := S.digitFiltrationModP k (A ·) (G.uniformModel k)
  have moderate : S.IsModerate A := by
    have one_le : (1 : ℝ) ≤ S.U := S.scales.le_monomial
    exact { card_le := mod_cast one_le, le := fun _ => low_le_smul (mod_cast one_le) }
  have reduces : G.ReducesAddingUniformNoise ξ T := by
    simpa [Stage.linearMap] using! G.reducesAddingUniformNoise_point (g := .id) moderate
  have truncated : G.ReducesAddingUniformNoise (fun k => (ξ k).truncate (2 ^ 20)) (T.truncate (2 ^ 20)) :=
    (reduces.inf (.const _)).sup (.const _)
  have thin : dist (T.truncate (2 ^ 20)) T < 2⁻¹ := (dist_comm ..).trans_lt G'.dist_truncate_lt
  have tails : ∀ᶠ k in stageUltrafilter F, dist ((ξ k).truncate (2 ^ 20)) (ξ k) ≤ 2⁻¹ :=
    (truncated.tendsto_dist reduces).eventually_le_const thin
  filter_upwards [tails, S.eventually_norm_sum_eq fun α => isCompactlySupported (A α),
    eventually_le_depth F n] with k near norm_eq deep
  have hE := G.uniform_uniformModel k
  have centred : (ξ k).mean = 0 :=
    ((S.digitFiltrationModP k (A ·)).dependsOnVar hE).mean_eq_zero hE.isLocal
  have unit : ‖ξ k‖ = 1 := by simp [ξ, norm_eq, profileInner, A, logInner_low S.depth_pos]
  let y := (S.spectralMeasure k).filtration 1 (.onAllDigits bandProfile)
  have digit : ξ k = y (reduction _ 1 ∘ (G.uniformModel k · ())) := by
    have one_digit : (A () : DigitProfile) = .onLowDigits 1 bandProfile := coe_low S.depth_pos
    simpa using! (S.spectralMeasure k).piFiltration_eq_coneSum_smul bandProfile hE
      (fun _ => deep.trans' S.depth_pos) (.refl _) (a := 1) (A := (A ·)) (zero := by simp)
      (eq := by simp [one_digit])
  have moved (Z c) : relVal ⊤ ((y Z).step c) = relVal ⊤ (y.1.step c) := by
    simp [relVal, CenteredFamily.toFun, step_group_smul, IsValuedAction.val_smul]
  refine { norm_eq := by simpa [digit] using unit, le_relVal := fun Z => ?_ }
  calc (2 ^ 23)⁻¹ ^ 2
    _ ≤ relVal ⊤ ((ξ k).step (-(1 / 2 ^ 27))) :=
        le_relVal_step_of_dist_truncate_le (RankModule.val_top_unit _) centred unit near
    _ = relVal ⊤ ((y Z).step (-(1 / 2 ^ 27))) := by rw [digit, moved, moved]
