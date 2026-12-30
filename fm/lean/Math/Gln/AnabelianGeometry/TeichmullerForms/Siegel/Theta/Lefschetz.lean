import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Transformation
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology

variable {n : Type} [Fintype n] [DecidableEq n] {τ : Matrix n n ℂ}

open MeasureTheory in
theorem tsum_signedWeight_mul_gaussian_ne_zero (hτ : τ ∈ upperHalfSpace n) {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M.PosDef) : ∑' m, signedWeight τ m * gaussian M (Int.cast ∘ m) ≠ 0 := by
  have hI := integral_gaussian_mul_e hM.inv
  rw [nonsing_inv_nonsing_inv _ hM.det_pos.ne'.isUnit] at hI
  have hi (b) : Integrable fun x => gaussian M⁻¹ x * e (x ⬝ᵥ b : ℝ) := .of_integral_ne_zero <| by
    simp [hI, (gaussian_pos _ _).ne', Real.sqrt_ne_zero'.2 hM.det_pos]
  have hs (x : n ⊕ n → ℝ) :
      HasSum (fun m => productCoeff τ 0 m * (gaussian M⁻¹ x * e (x ⬝ᵥ (Int.cast ∘ m) : ℝ)))
        (gaussian M⁻¹ x * ‖realTheta τ (J n ℝ *ᵥ x)‖ ^ 2 : ℝ) := by
    have (m : n ⊕ n → ℤ) : pairing (fun i => (m i : ℝ)) (J n ℝ *ᵥ x) = x ⬝ᵥ (Int.cast ∘ m) := by
      rw [pairing_swap, pairing_eq_dotProduct, J_mulVec_J_mulVec, neg_dotProduct, neg_neg]; rfl
    simpa [this, Complex.mul_conj', mul_left_comm] using
      (hasSum_realTheta_add_mul_conj hτ 0 (J n ℝ *ᵥ x)).mul_left (gaussian M⁻¹ x : ℂ)
  have hc : Summable fun m => ‖productCoeff τ 0 m‖ := by
    simpa only [norm_productCoeff hτ] using (summable_weight hτ 0).mul_left _
  have hcont : Continuous fun x => gaussian M⁻¹ x * ‖realTheta τ (J n ℝ *ᵥ x)‖ ^ 2 := by
    have := continuous_realTheta hτ
    unfold gaussian; fun_prop
  obtain ⟨y, hy⟩ := exists_realTheta_ne_zero hτ
  have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := volume) (x := -(J n ℝ *ᵥ y)) hcont
    (((hi 0).norm.const_mul (∑' m, ‖productCoeff τ 0 m‖)).mono' hcont.aestronglyMeasurable
      (.of_forall fun x => (Complex.norm_real _).symm.trans_le <|
        (hs x).norm_le_of_bounded (hc.hasSum.mul_right _) fun m => by simp [norm_e_ofReal]))
    (fun x => mul_nonneg (gaussian_pos _ _).le (sq_nonneg _))
    (by rw [mulVec_neg, J_mulVec_J_mulVec]; simp [hy, (gaussian_pos _ _).ne'])
  have := integral_tsum_of_summable_integral_norm (fun m => (hi (Int.cast ∘ m)).const_mul (productCoeff τ 0 m))
    (by simpa [norm_e_ofReal, integral_const_mul] using hc.mul_right _)
  simp only [(hs _).tsum_eq, integral_const_mul, hI, integral_complex_ofReal] at this
  simp only [productCoeff_zero, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_inj,
    mul_mul_mul_comm (meanSquare τ), tsum_mul_left] at this
  exact right_ne_zero_of_mul (this.trans_ne hpos.ne')

theorem tsum_signedWeight_smul_ne_zero (hτ : τ ∈ upperHalfSpace n) {N : ℤ} (hN : 1 < N) :
    ∑' m : n ⊕ n → ℤ, signedWeight τ (N • m) ≠ 0 := by
  have hN' : (1 : ℝ) < N := mod_cast hN
  simp only [signedWeight, splitForm_smul, _root_.zpow_mul, weight, lengthSq_zsmul]
  rcases Int.even_or_odd (N ^ 2) with h | h <;> rw [h.neg_one_zpow]
  · convert ((summable_of_posDef ((posDef_metric hτ).smul (a := (N ^ 2 / 2 : ℝ)) (by positivity))).tsum_pos
      (fun _ => (gaussian_pos _ _).le) 0 (gaussian_pos _ _)).ne' using 3
    rw [gaussian_smul_metric, _root_.one_zpow]
    ring_nf
  · convert tsum_signedWeight_mul_gaussian_ne_zero hτ
      ((posDef_metric hτ).smul (a := ((N ^ 2 - 1) / 2 : ℝ)) (by nlinarith)) using 3
    rw [gaussian_smul_metric, signedWeight, weight, mul_assoc, ← Real.exp_add]
    ring_nf

theorem exists_theta_ne_zero (p : ℕ) [hp : Fact p.Prime] (hτ : τ ∈ upperHalfSpace n) :
    ∃ y : n ⊕ n → ℚ_[p], ‖y‖ ≤ p ∧ theta τ y ≠ 0 := by
  by_contra! h
  have h₁ : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have H := hasSum_ballMean (hasSum_norm_theta_sq (p := p) hτ 1) 1
  have hz : ballMean 1 (fun y : n ⊕ n → ℚ_[p] => (‖1 * theta τ y‖ ^ 2 : ℝ)) = 0 := by
    refine div_eq_zero_iff.2 (.inl (Finset.sum_eq_zero fun k _ => ?_))
    dsimp only
    rw [h]
    · simp
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (i | i) <;> simpa [J_mulVec, hp.out.pos] using IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
  simp only [hz, fun m : n ⊕ n → ℤ => ballMean_stdChar ((norm_intCast_le m).trans (one_le_pow₀ (n := 1) h₁.le))] at H
  rw [← (smul_right_injective (n ⊕ n → ℤ) (Int.natCast_ne_zero.2 hp.out.ne_zero)).hasSum_iff fun m hm => by
    rw [ite_eq_right fun h => hm (exists_eq_prime_smul (h.trans_lt (by simpa using inv_lt_one_of_one_lt₀ h₁))),
      mul_zero]] at H
  refine mul_ne_zero (meanSquare_pos hτ).ne' (tsum_signedWeight_smul_ne_zero hτ (N := p) (mod_cast h₁)) ?_
  rw [← tsum_mul_left]
  refine (Complex.hasSum_ofReal.1 (H.congr_fun fun m => ?_)).tsum_eq
  rw [Function.comp_apply, norm_intCast_prime_smul, pow_one,
    ite_eq_left (mul_le_of_le_one_right (by positivity) (norm_intCast_le m))]
  simp

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
