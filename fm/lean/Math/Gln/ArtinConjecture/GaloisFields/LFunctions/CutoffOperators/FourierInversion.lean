import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped ContDiff FourierTransform
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW

lemma hat_eq (η : ℝ → ℂ) (θ : ℝ) : hat η (θ * I) = 𝓕 η (-θ / (2 * π)) := by
  rw [hat, Real.fourier_real_eq]
  congr 1; ext v
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (2 * π : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

lemma norm_fourier_le_int (g : ℝ → ℂ) (w : ℝ) : ‖𝓕 g w‖ ≤ ∫ v, ‖g v‖ := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1; ext v; simp [Circle.norm_smul]

lemma int_le_of_supp (g : ℝ → ℂ) (a b M : ℝ) (hab : a ≤ b) (hs : ∀ x, g x ≠ 0 → x ∈ Set.Icc a b)
    (hM : ∀ x, ‖g x‖ ≤ M) : ∫ v, ‖g v‖ ≤ (b - a) * M := by
  have h1 : ∫ v, ‖g v‖ = ∫ v in Set.Icc a b, ‖g v‖ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    by_contra h
    exact hx (hs x (by simpa using h))
  rw [h1]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc a b) (C := M)
    (f := fun v => (‖g v‖ : ℝ)) (by simp) (fun x _ => by simpa using hM x)
  rw [Real.volume_real_Icc_of_le hab] at this
  calc _ ≤ ‖∫ v in Set.Icc a b, ‖g v‖‖ := le_abs_self _
    _ ≤ _ := by linarith [this]


lemma iteratedDeriv_supp (η : ℝ → ℂ) (a b : ℝ) (hs : tsupport η ⊆ Set.Icc a b) (n : ℕ) (x : ℝ)
    (hx : iteratedDeriv n η x ≠ 0) : x ∈ Set.Icc a b := by
  apply hs
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) n
  rw [Function.mem_support, ← norm_ne_zero_iff, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact norm_ne_zero_iff.mpr hx

lemma integrable_iteratedDeriv (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (a b : ℝ) (hs : tsupport η ⊆ Set.Icc a b)
    (n : ℕ) : Integrable (iteratedDeriv n η) := by
  apply Continuous.integrable_of_hasCompactSupport (hη.continuous_iteratedDeriv n (by exact_mod_cast le_top))
  exact HasCompactSupport.intro isCompact_Icc (fun x hx => by
    by_contra h; exact hx (iteratedDeriv_supp η a b hs n x h))

lemma fourier_decay (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (a b M : ℝ) (L : ℕ) (hab : a ≤ b)
    (hs : tsupport η ⊆ Set.Icc a b) (hM : ∀ k ≤ L, ∀ x, ‖iteratedDeriv k η x‖ ≤ M) (w : ℝ) :
    ‖𝓕 η w‖ * (1 + |2 * π * w|) ^ L ≤ 2 ^ L * ((b - a) * M) := by
  have hk : ∀ k ≤ L, ‖𝓕 η w‖ * |2 * π * w| ^ k ≤ (b - a) * M := by
    intro k hkL
    have e := congrFun (Real.fourier_iteratedDeriv (N := ⊤) (n := k) (f := η) (by simpa using hη)
      (fun m _ => integrable_iteratedDeriv η hη a b hs m) (by simp)) w
    have h1 : ‖𝓕 (iteratedDeriv k η) w‖ ≤ (b - a) * M :=
      (norm_fourier_le_int _ w).trans (int_le_of_supp _ a b M hab
        (fun x hx => iteratedDeriv_supp η a b hs k x hx) (hM k hkL))
    rw [e, norm_smul, norm_pow] at h1
    have : ‖(2 * (π : ℂ) * I * (w : ℂ))‖ = |2 * π * w| := by
      rw [show (2 * (π : ℂ) * I * (w : ℂ)) = ((2 * π * w : ℝ) : ℂ) * I by push_cast; ring]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [this] at h1; linarith [mul_comm (|2 * π * w| ^ k) ‖𝓕 η w‖]
  have h0 := hk 0 (Nat.zero_le _)
  have hL := hk L le_rfl
  simp only [pow_zero, mul_one] at h0
  set y := |2 * π * w|
  have hy : 0 ≤ y := abs_nonneg _
  have hF : 0 ≤ ‖𝓕 η w‖ := norm_nonneg _
  rcases le_total y 1 with h | h
  · have : (1 + y) ^ L ≤ 2 ^ L := pow_le_pow_left₀ (by linarith) (by linarith) L
    calc ‖𝓕 η w‖ * (1 + y) ^ L ≤ ‖𝓕 η w‖ * 2 ^ L := mul_le_mul_of_nonneg_left this hF
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h0 (by positivity)
  · have : (1 + y) ^ L ≤ 2 ^ L * y ^ L := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) L
    calc ‖𝓕 η w‖ * (1 + y) ^ L ≤ ‖𝓕 η w‖ * (2 ^ L * y ^ L) := mul_le_mul_of_nonneg_left this hF
      _ = 2 ^ L * (‖𝓕 η w‖ * y ^ L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)


lemma hat_decay (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (a b M : ℝ) (L : ℕ) (hab : a ≤ b)
    (hs : tsupport η ⊆ Set.Icc a b) (hM : ∀ k ≤ L, ∀ x, ‖iteratedDeriv k η x‖ ≤ M) (θ : ℝ) :
    ‖hat η (θ * I)‖ * (1 + |θ|) ^ L ≤ 2 ^ L * ((b - a) * M) := by
  have h := fourier_decay η hη a b M L hab hs hM (-θ / (2 * π))
  have : 2 * π * (-θ / (2 * π)) = -θ := by field_simp
  rw [this, abs_neg] at h
  rwa [hat_eq]

lemma integrable_fourier (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (a b M : ℝ) (hab : a ≤ b)
    (hs : tsupport η ⊆ Set.Icc a b) (hM : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k η x‖ ≤ M) :
    Integrable (𝓕 η) := by
  have hi : Integrable η := by simpa using integrable_iteratedDeriv η hη a b hs 0
  have hc : Continuous (𝓕 η) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hi
  have hg : Integrable (fun w : ℝ => (2 ^ 2 * ((b - a) * M)) * (1 + ‖w‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul _
  refine hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  have h := fourier_decay η hη a b M 2 hab hs hM w
  have h1 : 1 + ‖w‖ ≤ 1 + |2 * π * w| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    nlinarith [abs_nonneg w, Real.pi_gt_three]
  have hpos : 0 < 1 + ‖w‖ := by positivity
  rw [Real.rpow_neg hpos.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖𝓕 η w‖ * (1 + ‖w‖) ^ 2 ≤ ‖𝓕 η w‖ * (1 + |2 * π * w|) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le h1 2) (norm_nonneg _)
    _ ≤ _ := h

lemma hat_inv (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (a b M : ℝ) (hab : a ≤ b)
    (hs : tsupport η ⊆ Set.Icc a b) (hM : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k η x‖ ≤ M) (ν : ℝ) :
    ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat η (θ * I) = 2 * π * η ν := by
  have hi : Integrable η := by simpa using integrable_iteratedDeriv η hη a b hs 0
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hη.continuous hi
    (integrable_fourier η hη a b M hab hs hM)) ν
  rw [Real.fourierInv_eq] at hinv
  set g : ℝ → ℂ := fun θ => exp (-((ν : ℂ) * (θ * I))) * hat η (θ * I) with hg
  have hcv := Measure.integral_comp_mul_left g (-(2 * π))
  have e : (fun w : ℝ => g (-(2 * π) * w)) = fun w => 𝐞 (inner ℝ w ν) • 𝓕 η w := by
    ext w
    simp only [hg, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [hat_eq]
    have : -(-(2 * π) * w) / (2 * π) = w := by field_simp
    push_cast
    rw [this]
    congr 1; congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [e, hinv] at hcv
  have h2 : |(-(2 * π))⁻¹| = (2 * π)⁻¹ := by
    rw [abs_inv, abs_neg, abs_of_pos (by positivity)]
  rw [h2] at hcv
  have : (2 * π : ℝ) ≠ 0 := by positivity
  have hc : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this
  rw [Complex.real_smul] at hcv
  rw [hcv]; push_cast; field_simp

end ArtinGaloisProofs.CutoffOperatorEstimate
