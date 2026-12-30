import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.JacobiTheta.HeatEquation

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG
variable {a u v τ : ℂ} {k : ℕ}

theorem thetaTerm_eq_cexp_mul_jacobiTheta_term (b x t : ℂ) (n : ℤ) :
    jt b x t n = cexp (2 * π * I * b * x + π * I * b ^ 2 * t) * jacobiTheta₂_term n (x + b * t) t := by
  rw [jt, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

theorem summable_norm_thetaTerm₂ {b x t : ℂ} (ht : 0 < t.im) : Summable fun n : ℤ => ‖jt b x t n‖ := by
  refine summable_norm_iff.mpr ?_
  exact (((summable_jacobiTheta₂_term_iff _ _).mpr ht).mul_left
    (cexp (2 * π * I * b * x + π * I * b ^ 2 * t))).congr fun n => (thetaTerm_eq_cexp_mul_jacobiTheta_term b x t n).symm

def IntPairSumEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun s := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2)) s
  invFun x := if (x.1 + x.2) % 2 = 0 then Sum.inl ((x.1 + x.2) / 2, (x.1 - x.2) / 2)
    else Sum.inr ((x.1 + x.2) / 2, (x.1 - x.2) / 2)
  left_inv s := by
    rcases s with ⟨p, q⟩ | ⟨p, q⟩
    · have h : (p + q + (p - q)) % 2 = 0 := by omega
      have h1 : (p + q + (p - q)) / 2 = p := by omega
      have h2 : (p + q - (p - q)) / 2 = q := by omega
      show (if (p + q + (p - q)) % 2 = 0 then Sum.inl ((p + q + (p - q)) / 2, (p + q - (p - q)) / 2)
        else Sum.inr ((p + q + (p - q)) / 2, (p + q - (p - q)) / 2)) = Sum.inl (p, q)
      rw [if_pos h, h1, h2]
    · have h : ¬ (p + q + 1 + (p - q)) % 2 = 0 := by omega
      have h1 : (p + q + 1 + (p - q)) / 2 = p := by omega
      have h2 : (p + q + 1 - (p - q)) / 2 = q := by omega
      show (if (p + q + 1 + (p - q)) % 2 = 0 then Sum.inl ((p + q + 1 + (p - q)) / 2, (p + q + 1 - (p - q)) / 2)
        else Sum.inr ((p + q + 1 + (p - q)) / 2, (p + q + 1 - (p - q)) / 2)) = Sum.inr (p, q)
      rw [if_neg h, h1, h2]
  right_inv x := by
    rcases x with ⟨m, n⟩
    by_cases h : (m + n) % 2 = 0
    · show Sum.elim (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) (fun p : ℤ × ℤ => (p.1 + p.2 + 1, p.1 - p.2))
        (if (m + n) % 2 = 0 then Sum.inl ((m + n) / 2, (m - n) / 2)
          else Sum.inr ((m + n) / 2, (m - n) / 2)) = (m, n)
      rw [if_pos h]
      show ((m + n) / 2 + (m - n) / 2, (m + n) / 2 - (m - n) / 2) = (m, n)
      rw [Prod.mk.injEq]
      constructor <;> omega
    · show Sum.elim (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) (fun p : ℤ × ℤ => (p.1 + p.2 + 1, p.1 - p.2))
        (if (m + n) % 2 = 0 then Sum.inl ((m + n) / 2, (m - n) / 2)
          else Sum.inr ((m + n) / 2, (m - n) / 2)) = (m, n)
      rw [if_neg h]
      show ((m + n) / 2 + (m - n) / 2 + 1, (m + n) / 2 - (m - n) / 2) = (m, n)
      rw [Prod.mk.injEq]
      constructor <;> omega

theorem intPairSumEquiv_inl (p : ℤ × ℤ) : IntPairSumEquiv (Sum.inl p) = (p.1 + p.2, p.1 - p.2) := rfl
theorem intPairSumEquiv_inr (p : ℤ × ℤ) : IntPairSumEquiv (Sum.inr p) = (p.1 + p.2 + 1, p.1 - p.2) := rfl

theorem thetaCharDeriv_zero_eq_jacobiTheta : ThetaCharDeriv 0 a u τ = exp (2 * π * I * a * u + π * I * a ^ 2 * τ) * jacobiTheta₂ (u + a * τ) τ := by
  simp only [ThetaCharDeriv, jacobiTheta₂, pow_zero, one_mul, thetaTerm_eq_cexp_mul_jacobiTheta_term]
  exact tsum_mul_left

theorem theta_characteristic_add (b : ℂ) : ThetaCharDeriv 0 (a + b) u τ = exp (2 * π * I * b * u + π * I * b ^ 2 * τ) * ThetaCharDeriv 0 a (u + b * τ) τ := by
  simp only [ThetaCharDeriv, pow_zero, one_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [jt]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem thetaCharDeriv_add_intCast (m : ℤ) : ThetaCharDeriv k (a + m) u τ = ThetaCharDeriv k a u τ := by
  unfold ThetaCharDeriv
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, Int.cast_add, jt]
  rw [show (n : ℂ) + (a + m) = n + m + a by ring]

theorem thetaDeriv_add_int (m : ℤ) : ThetaCharDeriv k a (u + m) τ = exp (2 * π * I * a * m) * ThetaCharDeriv k a u τ := by
  unfold ThetaCharDeriv
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [jt]
  have e : cexp (2 * π * I * (n + a) * (u + m) + π * I * (n + a) ^ 2 * τ) =
      cexp (2 * π * I * a * m) * cexp (2 * π * I * (n + a) * u + π * I * (n + a) ^ 2 * τ) := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n * m, by push_cast; ring⟩
  rw [e]
  ring

theorem thetaCharDeriv_neg : ThetaCharDeriv k a (-u) τ = (-1) ^ k * ThetaCharDeriv k (-a) u τ := by
  unfold ThetaCharDeriv
  conv_rhs => rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply, Int.cast_neg, jt]
  have hexp : cexp (2 * π * I * (n + a) * -u + π * I * (n + a) ^ 2 * τ) =
      cexp (2 * π * I * (-n + -a) * u + π * I * (-n + -a) ^ 2 * τ) := by
    congr 1
    ring
  have hpow : (2 * π * I * (-n + -a) : ℂ) ^ k = (-1) ^ k * (2 * π * I * (n + a)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have hk : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hexp, hpow]
  linear_combination (-((2 * π * I * (n + a)) ^ k *
    cexp (2 * π * I * (-n + -a) * u + π * I * (-n + -a) ^ 2 * τ))) * hk

theorem thetaDeriv_half_tau_add_eight (m : ℤ) : ThetaCharDeriv k (m / 2) u (τ + 8) = ThetaCharDeriv k (m / 2) u τ := by
  unfold ThetaCharDeriv
  refine tsum_congr fun n => ?_
  simp only [jt]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨4 * n ^ 2 + 4 * n * m + m ^ 2, by push_cast; ring⟩

theorem thetaCharDeriv_zero_addition_formula (h : 0 < τ.im) : ThetaCharDeriv 0 a (u + v) τ * ThetaCharDeriv 0 a (u - v) τ =
    ThetaCharDeriv 0 a (2 * u) (2 * τ) * ThetaCharDeriv 0 0 (2 * v) (2 * τ) + ThetaCharDeriv 0 (a + 1 / 2) (2 * u) (2 * τ) * ThetaCharDeriv 0 (1 / 2) (2 * v) (2 * τ) := by
  have h2 : 0 < (2 * τ).im := by
    rw [show (2 * τ).im = 2 * τ.im by simp]
    linarith
  simp only [ThetaCharDeriv, pow_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_thetaTerm₂ h) (summable_norm_thetaTerm₂ h),
    tsum_mul_tsum_of_summable_norm (summable_norm_thetaTerm₂ h2) (summable_norm_thetaTerm₂ h2),
    tsum_mul_tsum_of_summable_norm (summable_norm_thetaTerm₂ h2) (summable_norm_thetaTerm₂ h2)]
  have hF : Summable (fun z : ℤ × ℤ => jt a (u + v) τ z.1 * jt a (u - v) τ z.2) :=
    summable_mul_of_summable_norm (summable_norm_thetaTerm₂ h) (summable_norm_thetaTerm₂ h)
  have hFe := IntPairSumEquiv.summable_iff.mpr hF
  conv_lhs => rw [← IntPairSumEquiv.tsum_eq]
  rw [Summable.tsum_sum (f := fun c => jt a (u + v) τ (IntPairSumEquiv c).1 * jt a (u - v) τ (IntPairSumEquiv c).2)
    (by exact hFe.comp_injective Sum.inl_injective) (by exact hFe.comp_injective Sum.inr_injective)]
  refine congrArg₂ (· + ·) (tsum_congr fun p => ?_) (tsum_congr fun p => ?_)
  · show jt a (u + v) τ (IntPairSumEquiv (Sum.inl p)).1 * jt a (u - v) τ (IntPairSumEquiv (Sum.inl p)).2 = _
    rw [intPairSumEquiv_inl]
    simp only [jt]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · show jt a (u + v) τ (IntPairSumEquiv (Sum.inr p)).1 * jt a (u - v) τ (IntPairSumEquiv (Sum.inr p)).2 = _
    rw [intPairSumEquiv_inr]
    simp only [jt]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem exists_theta_div_one_add_eight_mul (h : 0 < τ.im) : ∃ R : ℂ, R ≠ 0 ∧ ∀ a u : ℂ,
    ThetaCharDeriv 0 a u (τ / (1 + 8 * τ)) = R * exp (8 * π * I * (1 + 8 * τ) * u ^ 2) * ThetaCharDeriv 0 a ((1 + 8 * τ) * u) τ := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at h
  have hc : 1 + 8 * τ ≠ 0 := by
    intro hh
    have := congrArg Complex.im hh
    simp at this
    linarith
  have hs' : (-I * (τ / (1 + 8 * τ))) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro hh
    exact (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero hτ0 hc)) hh.1
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro hh
    exact (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0) hh.1
  have hneg : -1 / (τ / (1 + 8 * τ)) = -1 / τ - 8 := by
    field_simp
    ring
  have hper : ∀ w x : ℂ, jacobiTheta₂ w (x - 8) = jacobiTheta₂ w x := by
    intro w x
    have hx : x = x - 8 + 2 + 2 + 2 + 2 := by ring
    conv_rhs => rw [hx]
    rw [jacobiTheta₂_add_right, jacobiTheta₂_add_right, jacobiTheta₂_add_right,
      jacobiTheta₂_add_right]
  have hinv : ∀ w : ℂ, jacobiTheta₂ w (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 * τ) * jacobiTheta₂ (w * τ) τ := by
    intro w
    rw [jacobiTheta₂_functional_equation (w * τ) τ]
    have h1 : w * τ / τ = w := by field_simp
    have h0 : π * I * w ^ 2 * τ + -π * I * (w * τ) ^ 2 / τ = 0 := by
      field_simp
      ring
    have h3 : cexp (π * I * w ^ 2 * τ) * cexp (-π * I * (w * τ) ^ 2 / τ) = 1 := by
      rw [← Complex.exp_add, h0, Complex.exp_zero]
    have hs1 : (-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ)) = 1 := mul_one_div_cancel hs
    rw [h1]
    linear_combination (-(cexp (π * I * w ^ 2 * τ) * cexp (-π * I * (w * τ) ^ 2 / τ) *
      jacobiTheta₂ w (-1 / τ))) * hs1 + (-jacobiTheta₂ w (-1 / τ)) * h3
  refine ⟨1 / (-I * (τ / (1 + 8 * τ))) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ),
    mul_ne_zero (one_div_ne_zero hs') hs, fun a u => ?_⟩
  rw [thetaCharDeriv_zero_eq_jacobiTheta, thetaCharDeriv_zero_eq_jacobiTheta, jacobiTheta₂_functional_equation (u + a * (τ / (1 + 8 * τ))) (τ / (1 + 8 * τ)),
    hneg, hper, hinv]
  have hττ : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ0
  have hcc : (1 + 8 * τ) * (1 + 8 * τ)⁻¹ = 1 := mul_inv_cancel₀ hc
  have hX : (u + a * (τ / (1 + 8 * τ))) / (τ / (1 + 8 * τ)) * τ = (1 + 8 * τ) * u + a * τ := by
    rw [div_div_eq_mul_div]
    linear_combination (u * (1 + 8 * τ) + a * τ * ((1 + 8 * τ) * (1 + 8 * τ)⁻¹)) * hττ + (a * τ) * hcc
  rw [hX]
  have hE : cexp (2 * π * I * a * u + π * I * a ^ 2 * (τ / (1 + 8 * τ))) *
      cexp (-π * I * (u + a * (τ / (1 + 8 * τ))) ^ 2 / (τ / (1 + 8 * τ))) *
      cexp (π * I * ((u + a * (τ / (1 + 8 * τ))) / (τ / (1 + 8 * τ))) ^ 2 * τ) =
      cexp (8 * π * I * (1 + 8 * τ) * u ^ 2) * cexp (2 * π * I * a * ((1 + 8 * τ) * u) + π * I * a ^ 2 * τ) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [div_div_eq_mul_div]
    linear_combination (π * I * (8 * (1 + 8 * τ) * (u + a * (τ * (1 + 8 * τ)⁻¹)) ^ 2 +
      (u + a * (τ * (1 + 8 * τ)⁻¹)) ^ 2 * τ⁻¹ * (1 + 8 * τ) ^ 2)) * hττ +
      (π * I * (16 * a * u * τ + 8 * a ^ 2 * τ ^ 2 * (1 + 8 * τ)⁻¹ + a ^ 2 * τ)) * hcc
  linear_combination (1 / (-I * (τ / (1 + 8 * τ))) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) *
    jacobiTheta₂ ((1 + 8 * τ) * u + a * τ) τ) * hE

theorem theta_inversion_at_I : ThetaCharDeriv 0 0 u I = exp (-π * u ^ 2) * ThetaCharDeriv 0 0 (-I * u) I := by
  have h0 : ∀ x : ℂ, ThetaCharDeriv 0 0 x I = jacobiTheta₂ x I := by
    intro x
    rw [thetaCharDeriv_zero_eq_jacobiTheta]
    simp
  rw [h0, h0, jacobiTheta₂_functional_equation u I]
  have e1 : -I * I = 1 := by linear_combination (-1 : ℂ) * I_sq
  have e2 : u / I = -I * u := by
    rw [div_eq_iff I_ne_zero]
    linear_combination u * I_sq
  have e3 : (-1 : ℂ) / I = I := by
    rw [div_eq_iff I_ne_zero]
    linear_combination (-1 : ℂ) * I_sq
  have e4 : cexp (-π * I * u ^ 2 / I) = cexp (-π * u ^ 2) := by
    congr 1
    rw [div_eq_iff I_ne_zero]
    ring
  rw [e1, e2, e3, e4, Complex.one_cpow, div_one, one_mul]

end MumfordTateTateForms.LG
