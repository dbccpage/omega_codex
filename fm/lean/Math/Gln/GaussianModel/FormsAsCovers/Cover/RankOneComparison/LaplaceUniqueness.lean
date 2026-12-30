import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Probability.Moments.ComplexMGF
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.Main
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.PositiveThetaProfile

noncomputable section

namespace FormsAsCovers.Cover.Link
open Real MeasureTheory Filter Topology ProbabilityTheory
open FormsAsCovers.Graph.Base (Fast cut)
open scoped ENNReal

variable {Θ W g : ℝ → ℝ} {μ μ' : Measure ℝ} {r σ : ℝ}

theorem cut_nonneg (r σ) : 0 ≤ cut r σ := le_max_left ..

theorem cut_le (r σ) : cut r σ ≤ 1 := by simp [cut]

theorem cut_eq_one (l : |σ| ≤ r) : cut r σ = 1 := by unfold cut; grind

theorem cut_eq_zero (l : r + 1 ≤ |σ|) : cut r σ = 0 := by unfold cut; grind

@[fun_prop] theorem continuous_cut (r) : Continuous (cut r) := by unfold cut; fun_prop

theorem compact_cut (r) : HasCompactSupport (cut r) := .intro (isCompact_closedBall 0 (r + 1)) fun σ m => cut_eq_zero (le_of_lt (by simpa using m))

theorem tail_le {w M a b : ℝ} (l : |w| ≤ M * exp (-(a + b) * |σ|)) (p : 0 ≤ b) (r) : |w - w * cut r σ| ≤ |M| * exp (-b * r) * exp (-a * |σ|) := by
  obtain k | k := le_total |σ| r
  · rw [cut_eq_one k, mul_one, sub_self, abs_zero]; positivity
  grw [← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (cut_le ..)), ← cut_nonneg, sub_zero, mul_one, l, ← le_abs_self M, mul_assoc, ← exp_add]
  · have := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans l) (exp_pos _)
    gcongr _ * exp ?_; nlinarith

theorem tendsto_tail {b : ℝ} (p : 0 < b) (M) : Tendsto (fun r : ℕ => M * exp (-b * r)) atTop (𝓝 0) := by
  simpa using (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop p)).const_mul M

theorem _root_.FormsAsCovers.Graph.Base.Fast.exists_le (h : Fast Θ) (K a : ℝ) : ∃ M, ∀ σ, |Θ σ| ≤ M * exp (a * σ - K * |σ|) := by
  obtain ⟨⟨A, x⟩, B, y⟩ := And.intro (h.2 (a - K)) (h.2 (a + K))
  refine ⟨max A B, fun σ => ?_⟩
  obtain e | e := abs_choice σ
  · grw [x, e, ← le_max_left, sub_mul]
  · grw [y, e, ← le_max_right, add_mul, mul_neg, sub_neg_eq_add]

theorem ext_of_translates [SFinite μ] [SFinite μ'] (h : Fast Θ) (pos : ∀ σ, 0 < Θ σ) (fin : ∀ᶠ c in 𝓝 0, Integrable (fun σ => exp (c * σ)) μ')
    (e : ∀ r, ∫⁻ σ, .ofReal (Θ (σ - r)) ∂μ = ∫⁻ σ, .ofReal (Θ (σ - r)) ∂μ') : μ = μ' := by
  have cont := h.1
  have key (μ : Measure ℝ) [SFinite μ] (c) : ∫⁻ r, .ofReal (exp (c * r)) * ∫⁻ σ, .ofReal (Θ (σ - r)) ∂μ =
      (∫⁻ σ, .ofReal (exp (c * σ)) ∂μ) * ∫⁻ t, .ofReal (|Θ t| * exp (-c * t)) := by
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun σ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_sub_left_eq_self _ σ]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, abs_of_pos (pos t), mul_left_comm, ← exp_add]; ring_nf
  have same (c) : ∫⁻ σ, .ofReal (exp (c * σ)) ∂μ = ∫⁻ σ, .ofReal (exp (c * σ)) ∂μ' := by
    refine (ENNReal.mul_left_inj ?_ (h.integrable_exp (-c)).lintegral_lt_top.ne).1 (by rw [← key, ← key]; simp only [e])
    rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp _) (.of_forall fun _ => by positivity)]
    exact (ENNReal.ofReal_pos.2 (integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop) (h.integrable_exp _) (fun _ => by positivity) (by simp [(pos 0).ne']))).ne'
  have total : μ .univ = μ' .univ := by simpa using same 0
  have : IsFiniteMeasure μ' := by simpa [integrable_const_iff] using fin.self_of_nhds
  have : IsFiniteMeasure μ := ⟨total ▸ measure_lt_top ..⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  refine (eqOn_complexMGF_of_mgf' (funext fun c => ?_) (by simp only [← Measure.measure_univ_eq_zero, total])
    (show _ ∈ interior _ by rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]; exact mem_interior_iff_mem_nhds.2 fin)).symm
  simp only [mgf, id]
  rw [integral_eq_lintegral_of_nonneg_ae, integral_eq_lintegral_of_nonneg_ae, same] <;> first | fun_prop | exact .of_forall fun _ => (exp_pos _).le

def Falls (W : ℝ → ℝ) : Prop := Continuous W ∧ ∃ M, ∀ σ, |W σ| ≤ M * exp (-|σ|)

variable {ν : (ℝ → ℝ) →ₗ[ℝ] ℝ} (pos : ∀ (f : ℝ → ℝ) M, 0 ≤ f → (∀ σ, f σ ≤ M * exp (-(3 / 4) * |σ|)) → 0 ≤ ν f)
include pos

theorem exists_measure : ∃ μ : Measure ℝ, SFinite μ ∧ ∀ W, Falls W → Integrable W μ ∧ ∫ σ, W σ ∂μ = ν W := by
  obtain ⟨μ, _, eq⟩ : ∃ μ : Measure ℝ, μ.Regular ∧ ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → ∫ σ, f σ ∂μ = ν f := by
    let Λ : CompactlySupportedContinuousMap ℝ ℝ →ₚ[ℝ] ℝ := .mk₀ ⟨⟨fun f => ν f, fun _ _ => ν.map_add ..⟩, fun _ _ => ν.map_smul ..⟩ fun f p => by
      obtain ⟨M, l⟩ := (f.hasCompactSupport.mul_right (f' := fun σ => (exp (-(3 / 4) * |σ|))⁻¹)).exists_bound_of_continuous (f.1.2.mul (by fun_prop (disch := simp)))
      exact pos f M p fun σ => (div_le_iff₀ (exp_pos _)).1 ((le_abs_self _).trans (l σ))
    exact ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f c k => RealRMK.integral_rieszMeasure Λ ⟨⟨f, c⟩, k⟩⟩
  have lim {W} : Falls W → Tendsto (fun r : ℕ => ∫ σ, W σ * cut r σ ∂μ) atTop (𝓝 (ν W)) := fun ⟨c, M, l⟩ => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      (zero_mul (ν fun σ => exp (-(3 / 4) * |σ|)) ▸ (tendsto_tail (b := 1 / 4) (by simp) |M|).mul_const _))
    have k (σ) := abs_le.1 (tail_le (σ := σ) (M := M) (a := 3 / 4) (b := 1 / 4) ((l σ).trans_eq (by norm_num)) (by simp) r)
    generalize |M| * exp (-(1 / 4) * r) = C at k ⊢
    have a := pos (C • (fun σ => exp (-(3 / 4) * |σ|)) + (W - fun σ => W σ * cut r σ)) (2 * C) (fun σ => by dsimp; linarith [k σ]) fun σ => by dsimp; linarith [k σ]
    have b := pos (C • (fun σ => exp (-(3 / 4) * |σ|)) - (W - fun σ => W σ * cut r σ)) (2 * C) (fun σ => by dsimp; linarith [k σ]) fun σ => by dsimp; linarith [k σ]
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at a b
    rw [eq (fun σ => W σ * cut r σ) (by fun_prop) (compact_cut r).mul_left, dist_eq, abs_le]; constructor <;> linarith
  have ev (W : ℝ → ℝ) (σ) : Tendsto (fun r : ℕ => W σ * cut r σ) atTop (𝓝 (W σ)) :=
    tendsto_nhds_of_eventually_eq ((tendsto_natCast_atTop_atTop.eventually_ge_atTop |σ|).mono fun r l => by simp [cut_eq_one l])
  refine ⟨μ, inferInstance, fun W h => ?_⟩
  have c := h.1
  have int : Integrable W μ := by
    obtain ⟨B, le⟩ := (lim (W := (|W ·|)) ⟨c.abs, by simpa using h.2⟩).bddAbove_range
    refine (aecover_closedBall (x := 0) (tendsto_natCast_atTop_atTop)).integrable_of_integral_norm_bounded B
      (fun _ => c.continuousOn.integrableOn_compact (isCompact_closedBall ..)) (.of_forall fun r => le_trans ?_ (le ⟨r, rfl⟩))
    exact (setIntegral_congr_fun measurableSet_closedBall fun σ m => by simp [cut_eq_one (mem_closedBall_zero_iff.1 m)]).trans_le
      (setIntegral_le_integral ((c.abs.mul (continuous_cut r)).integrable_of_hasCompactSupport (compact_cut r).mul_left)
        (.of_forall fun _ => mul_nonneg (abs_nonneg _) (cut_nonneg ..)))
  refine ⟨int, tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ (fun _ => by fun_prop) int.norm (fun r => .of_forall fun σ => ?_) (.of_forall (ev W))) (lim h)⟩
  grw [norm_mul, norm_of_nonneg (cut_nonneg ..), cut_le, mul_one]

theorem hasSum_of_translates (h : Fast Θ) (p : ∀ σ, 0 < Θ σ) (nonneg : 0 ≤ g) (fin : ∀ᶠ c in 𝓝 0, Summable fun σ => g σ * exp (c * σ))
    (e : ∀ r : ℚ, ν (Θ <| · - r) = ∑' σ, g σ * Θ (σ - r)) (w : Falls W) : ν W = ∑' σ, g σ * W σ := by
  obtain ⟨μ, _, eq⟩ := exists_measure pos
  have sum : Summable g := by simpa using fin.self_of_nhds
  have := sum.countable_support.to_subtype
  obtain ⟨μ', _, eq'⟩ : ∃ μ' : Measure ℝ, SFinite μ' ∧ ∀ f : ℝ → ℝ, Summable (fun σ => g σ * f σ) → Integrable f μ' ∧ ∫ σ, f σ ∂μ' = ∑' σ, g σ * f σ := by
    have t (σ) := ENNReal.toReal_ofReal (nonneg σ)
    refine ⟨.sum fun σ : g.support => ENNReal.ofReal (g σ) • Measure.dirac σ.1, inferInstance, fun f s => ⟨?_, ?_⟩⟩
    · apply integrable_sum_dirac (f := f) (x := fun σ : g.support => σ.1) (c := fun σ => .ofReal (g σ.1)) fun _ => ENNReal.ofReal_ne_top
      refine (s.abs.comp_injective (Subtype.val_injective (p := (· ∈ g.support)))).congr fun σ => ?_
      rw [t, Function.comp_apply, abs_mul, abs_of_nonneg (nonneg σ), norm_eq_abs]
    rw [integral_sum_dirac fun _ => ENNReal.ofReal_ne_top]
    simp only [t, smul_eq_mul]
    exact tsum_subtype_eq_of_support_subset (f := fun σ => g σ * f σ) (Function.support_mul_subset_left g f)
  have falls {W} (h : Falls W) := eq' W (h.2.elim fun M l => (sum.mul_right |M|).of_norm_bounded fun σ => by
    have : 0 ≤ g σ := nonneg σ
    grw [norm_mul, norm_of_nonneg this, norm_eq_abs, l, mul_le_mul (le_abs_self M) (exp_le_one_iff.2 (by simp)) (exp_pos _).le (abs_nonneg _), mul_one])
  obtain ⟨M, l⟩ := h.exists_le 1 0
  have c := h.1
  have bound (r σ) {s} (k : |r| ≤ s) : |Θ (σ - r)| ≤ |M| * exp s * exp (-|σ|) := (l _).trans <| by
    rw [mul_assoc, ← exp_add]; gcongr; exacts [le_abs_self _, by linarith [abs_sub_abs_le_abs_sub σ r]]
  have move (r) : Falls (Θ <| · - r) := ⟨by fun_prop, _, (bound r · le_rfl)⟩
  have cont (μ : Measure ℝ) (i : ∀ {W}, Falls W → Integrable W μ) : Continuous fun r => ∫ σ, Θ (σ - r) ∂μ := continuous_iff_continuousAt.2 fun r =>
    continuousAt_of_dominated (.of_forall fun r => (i (move r)).1) (((continuous_abs.tendsto r).eventually_le_const (lt_add_one |r|)).mono fun s k =>
      .of_forall (bound s · k)) (i ⟨by fun_prop, |M| * exp (|r| + 1), by simp⟩) (.of_forall fun _ => by fun_prop)
  have same := congrFun <| Rat.denseRange_cast.equalizer (cont μ (eq _ · |>.1)) (cont μ' (falls · |>.1)) <| funext fun r =>
    (eq _ (move r)).2.trans ((e r).trans (falls (move r)).2.symm)
  rw [← (eq W w).2, ← (falls w).2, ext_of_translates (μ := μ) (μ' := μ') h p (fin.mono fun _ s => (eq' _ s).1) fun r => ?_]
  rw [← ofReal_integral_eq_lintegral_ofReal (eq _ (move r)).1, ← ofReal_integral_eq_lintegral_ofReal (falls (move r)).1, same] <;> exact .of_forall fun _ => (p _).le

end FormsAsCovers.Cover.Link
