import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergDecay
open Filter Topology MeasureTheory ArtinGalois.TFan ArtinGalois.TFanR

theorem exp_neg_le (c : ℝ) (hc : 0 < c) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(c * t)) ≤ Real.exp c * (m.factorial : ℝ) / c ^ m * (1 + t) ^ (-(m : ℝ)) := by
  have h1 : (0:ℝ) < 1 + t := by linarith
  have h := Real.pow_div_factorial_le_exp (x := c * (1 + t)) (by positivity) m
  rw [Real.rpow_neg h1.le, Real.rpow_natCast]
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [show Real.exp c * (m.factorial : ℝ) / c ^ m * ((1 + t) ^ m)⁻¹
      = Real.exp c * (m.factorial : ℝ) / (c ^ m * (1 + t) ^ m) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp (-(c * t)) * (c ^ m * (1 + t) ^ m)
      ≤ Real.exp (-(c * t)) * (Real.exp (c * (1 + t)) * (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp c * (m.factorial : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem integrable_exp_neg_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] (c : ℝ) (hc : 0 < c) :
    Integrable (fun y : F => Real.exp (-(c * ‖y‖))) μ := by
  set m := Module.finrank ℝ F + 1 with hm
  have hint := (integrable_one_add_norm (μ := μ) (E := F) (r := (m : ℝ)) (by simp [hm])).const_mul
    (Real.exp c * (m.factorial : ℝ) / c ^ m)
  refine hint.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_le c hc m ‖y‖ (norm_nonneg y)

theorem bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E} (hΩ : OpenCone Ω)
    {x : E} (hx : x ∈ Ω) : ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ openDualCone Ω, c * ‖ξ‖ ≤ inner ℝ ξ x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ.1 x hx
  refine ⟨r / 2, half_pos hr, fun ξ hξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hne
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hne
  have hp : x - (r / 2 / ‖ξ‖) • ξ ∈ Ω := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hn.ne']
    linarith
  have h := hξ _ (subset_closure hp) (fun h0 => hΩ.2.2.2.1 (h0 ▸ hp))
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have e : r / 2 / ‖ξ‖ * ‖ξ‖ ^ 2 = r / 2 * ‖ξ‖ := by field_simp
  linarith

theorem decay {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : Set E)
    (hΩ : OpenCone Ω) (x : E) (hx : x ∈ Ω) (b : E) (hb : b ∈ closure Ω) (hb0 : b ≠ 0) :
    Tendsto (fun t : ℝ => kv Ω (x + t • b)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hbd⟩ := bound hΩ hx
  unfold kv
  have hcy : Continuous (fun y => (coord E).symm y) := (coord E).symm.continuous
  have hT : MeasurableSet {y | c * ‖y‖ ≤ inner ℝ ((coord E).symm y) x ∧ 0 < inner ℝ ((coord E).symm y) b} :=
    (isClosed_le (continuous_const.mul continuous_norm)
      (hcy.inner (continuous_const (y := x)) (𝕜 := ℝ))).measurableSet.inter
      (isOpen_lt continuous_const (hcy.inner (continuous_const (y := b)) (𝕜 := ℝ))).measurableSet
  have hae : ∀ᵐ y ∂(volume.restrict ((coord E).symm ⁻¹' openDualCone Ω)),
      c * ‖y‖ ≤ inner ℝ ((coord E).symm y) x ∧ 0 < inner ℝ ((coord E).symm y) b := by
    refine ae_restrict_of_ae_restrict_of_subset (t := {y | c * ‖y‖ ≤ inner ℝ ((coord E).symm y) x ∧
      0 < inner ℝ ((coord E).symm y) b}) (fun y hy => ?_) (ae_restrict_mem hT)
    exact ⟨by simpa using hbd _ hy, hy b hb hb0⟩
  have key : ∀ (t : ℝ) (ξ : E), Real.exp (-inner ℝ ξ (x + t • b)) = Real.exp (-inner ℝ ξ x + -(t * inner ℝ ξ b)) := by
    intro t ξ
    rw [inner_add_right, real_inner_smul_right, neg_add]
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict ((coord E).symm ⁻¹' openDualCone Ω))
    (l := (atTop : Filter ℝ))
    (F := fun t y => Real.exp (-inner ℝ ((coord E).symm y) (x + t • b)))
    (f := fun _ => (0:ℝ)) (fun y => Real.exp (-(c * ‖y‖))) ?_ ?_ ?_ ?_
  · simpa using h
  · exact Eventually.of_forall fun t =>
      (Real.continuous_exp.comp (hcy.inner continuous_const).neg).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    filter_upwards [hae] with y hy
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, key]
    apply Real.exp_le_exp.2
    have := mul_nonneg ht hy.2.le
    linarith [hy.1]
  · exact (integrable_exp_neg_norm volume c hc).restrict
  · filter_upwards [hae] with y hy
    simp only [key]
    exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hy.2)))

end ArtinGaloisProofs.KoecherVinbergDecay

theorem ArtinGalois.TFanR.kVDecay_holds : ArtinGalois.TFanR.KoszulVinbergTendstoZero := by
  unfold ArtinGalois.TFanR.KoszulVinbergTendstoZero
  intro E _ _ _ Ω hΩ x hx b hb hb0
  exact ArtinGaloisProofs.KoecherVinbergDecay.decay Ω hΩ x hx b hb hb0
