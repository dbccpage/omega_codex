import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GaussSums.FourierTransformOnUnits

open Filter Complex MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussSumSingleShell₂

variable {K : Type} [NormedField K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
variable {μ : Measure K} {ψ : K → ℂ} {ρ : ℝ} {ξ : Kˣ →* ℂˣ} {ϖ : Kˣ} {t : K}

theorem integral_ball_character_eq_ite [μ.IsAddHaarMeasure] (D : Dat μ ψ ρ ξ ϖ t) (b : K) (hb : b ≠ 0) (w : K) :
    ∫ y, hB ‖b‖ y * ψ (y * w) ∂μ = if ‖w‖ ≤ ρ / ‖b‖ then ∫ y, hB ‖b‖ y ∂μ else 0 := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  split_ifs with hw
  · congr 1; funext y; unfold hB
    split_ifs with hy
    · rw [D.one, mul_one]
      rw [norm_mul]
      calc ‖y‖ * ‖w‖ ≤ ‖b‖ * (ρ / ‖b‖) := mul_le_mul hy hw (norm_nonneg _) hb'.le
        _ = ρ := by field_simp
    · simp
  · obtain ⟨y', hy', h1⟩ := D.non (b * w) (by rw [norm_mul]; rw [not_le, div_lt_iff₀' hb'] at hw; exact hw)
    have h := integral_add_right_eq_self (μ := μ) (fun y => hB ‖b‖ y * ψ (y * w)) (b * y')
    have h2 : (fun y => hB ‖b‖ (y + b * y') * ψ ((y + b * y') * w)) = fun y => ψ (b * w * y') * (hB ‖b‖ y * ψ (y * w)) := by
      funext y
      rw [hB_add_of_norm_le y (b * y') (by rw [norm_mul]; nlinarith), add_mul, D.add, show b * y' * w = b * w * y' by ring]; ring
    rw [h2, integral_const_mul] at h
    have h3 : (ψ (b * w * y') - 1) * ∫ y, hB ‖b‖ y * ψ (y * w) ∂μ = 0 := by linear_combination h
    exact (mul_eq_zero.1 h3).resolve_left fun h4 => h1 (sub_eq_zero.1 h4)

theorem exI [ProperSpace K] [μ.IsAddHaarMeasure] (D : Dat μ ψ ρ ξ ϖ t) : ∃ e : ℤ, ∫ x, gI ψ ξ ϖ e x ∂μ ≠ 0 := by
  by_contra hc
  push Not at hc
  have ht : 0 < ‖t‖ := norm_pos_iff.2 D.t0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ / ‖t‖) (show 1 < ‖t⁻¹‖ by rw [norm_inv]; exact (one_lt_inv₀ ht).2 D.t1)
  obtain ⟨b, hbn⟩ : ∃ b : K, ρ / ‖t‖ < ‖b‖ := ⟨t⁻¹ ^ n, by rw [norm_pow]; exact hn⟩
  have hb' : 0 < ‖b‖ := lt_trans (div_pos D.pos ht) hbn
  have hb : b ≠ 0 := norm_pos_iff.1 hb'
  have hδ : ρ / ‖b‖ ≤ ‖t‖ := by
    rw [div_le_iff₀ hb']; rw [div_lt_iff₀ ht] at hbn; nlinarith
  have cf : Continuous (fU ξ) := lc_cont _ ht (unitFunction_add_of_norm_le D)
  have ch : Continuous (hB (K := K) ‖b‖) := lc_cont _ hb' hB_add_of_norm_le
  have cp : Continuous ψ := lc_cont _ D.pos (psi_inv D)
  have hint : Integrable (Function.uncurry fun x y : K => fU ξ x * (hB ‖b‖ y * ψ (y * (x - 1)))) (μ.prod μ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (cf.comp continuous_fst).mul ((ch.comp continuous_snd).mul (cp.comp (continuous_snd.mul (continuous_fst.sub continuous_const))))
    · refine HasCompactSupport.intro ((isCompact_closedBall (0 : K) 1).prod (isCompact_closedBall (0 : K) ‖b‖)) fun p hp => ?_
      simp only [mem_prod, Metric.mem_closedBall, dist_zero_right, not_and_or, not_le] at hp
      simp only [Function.uncurry]
      rcases hp with hp | hp
      · rw [fU, if_neg hp.ne', zero_mul]
      · rw [hB, if_neg (not_le.2 hp)]; simp
  have sw := integral_integral_swap hint
  have r1 : ∀ y, ∫ x, fU ξ x * (hB ‖b‖ y * ψ (y * (x - 1))) ∂μ = 0 := by
    intro y
    have : (fun x => fU ξ x * (hB ‖b‖ y * ψ (y * (x - 1)))) = fun x => (hB ‖b‖ y * ψ (-y)) * (fU ξ x * ψ (x * y)) := by
      funext x; rw [show y * (x - 1) = x * y + -y by ring, D.add]; ring
    rw [this, integral_const_mul, F0 D hc y, mul_zero]
  have r2 : ∀ x, ∫ y, fU ξ x * (hB ‖b‖ y * ψ (y * (x - 1))) ∂μ = (∫ y, hB ‖b‖ y ∂μ) * (if ‖x - 1‖ ≤ ρ / ‖b‖ then (1 : ℂ) else 0) := by
    intro x
    rw [integral_const_mul, integral_ball_character_eq_ite D b hb]
    split_ifs with hx
    · have hx1 : ‖x - 1‖ < 1 := lt_of_le_of_lt (hx.trans hδ) D.t1
      have hn : ‖x‖ = 1 := by
        have := norm_add_eq_of_norm_lt (x := (1 : K)) (z := x - 1) (by rw [norm_one]; exact hx1)
        rwa [add_sub_cancel, norm_one] at this
      have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
      have := X_unit ξ (Units.mk0 x hx0)
      rw [D.xt _ (by simpa using hx.trans hδ)] at this
      rw [fU, if_pos hn]
      simp only [Units.val_mk0, Units.val_one] at this
      rw [this]; ring
    · simp
  simp only [r1, r2, integral_zero, integral_const_mul] at sw
  have n1 : ∫ y : K, hB ‖b‖ y ∂μ ≠ 0 := by
    have := ball_ne (μ := μ) (0 : K) hb'
    simpa [hB] using this
  exact (mul_ne_zero n1 (ball_ne (μ := μ) (1 : K) (div_pos D.pos hb'))) sw

theorem pure [ProperSpace K] [μ.IsAddHaarMeasure] (D : Dat μ ψ ρ ξ ϖ t) : ∃ (d : ℤ) (γ : ℂ), γ ≠ 0 ∧ ∀ e : ℤ, ∫ x, gI ψ ξ ϖ e x ∂μ = if e = d then γ else 0 := by
  obtain ⟨d, hd⟩ := exI D
  refine ⟨d, _, hd, fun e => ?_⟩
  split_ifs with h
  · rw [h]
  · by_contra hc
    rcases lt_or_gt_of_ne h with h | h
    · exact l4 D h hc hd
    · exact l4 D h hd hc

end GeneralLinearForms.Proofs₂.GaussSumSingleShell₂
