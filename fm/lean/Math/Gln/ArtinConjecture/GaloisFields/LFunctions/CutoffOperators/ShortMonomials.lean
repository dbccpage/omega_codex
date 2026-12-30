import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.GridConvolution
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.SeriesProperties
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9

variable {B : Base}

def Sfin (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hA : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) : Finset (B.P →₀ ℕ) :=
  ((hM B.toPlaces hA).2.1 Y).2.toFinset

lemma len_ge_one (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hA : B.toPlaces.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) : 1 ≤ len μ :=
  ((hM B.toPlaces hA).2.2.2.1 μ 0).2.1

lemma cpow_len (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hA : B.toPlaces.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) (u : ℂ) :
    ((len μ : ℕ) : ℂ) ^ (-u) = exp (-((Real.log (len μ) : ℂ) * u)) := by
  have h1 : (1 : ℝ) ≤ len μ := by exact_mod_cast len_ge_one hM hA μ
  have hne : ((len μ : ℕ) : ℂ) ≠ 0 := by
    have : (len μ : ℕ) ≠ 0 := by have := len_ge_one hM hA μ; omega
    exact_mod_cast this
  rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_log (by linarith)]
  push_cast; ring_nf

lemma isExponentialSumOnLine_action (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (W : TowerWithFamilies B) (hA : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (η : ℝ → ℂ) (Y0 : ℝ)
    (hη : ∀ x, Y0 < x → η x = 0) (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (z : W.Pt i) (σ : ℝ) :
    IsExponentialSumOnLine σ (Sfin hM hA (Real.exp Y0)) (fun μ => Real.log (len μ))
      (fun μ => η (Real.log (len μ)) * mono W.φ μ * MvPowerSeries.coeff μ Φ z) (fun u => act W i η Φ u z) := by
  intro u _
  unfold act
  simp only
  rw [finsum_eq_sum_of_support_subset (s := Sfin hM hA (Real.exp Y0))]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ((hM B.toPlaces hA).2.2.2.2.1 μ W.φ u), cpow_len hM hA]
    ring
  · intro μ hμ
    rw [Function.mem_support] at hμ
    simp only [Sfin, Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    by_contra h
    apply hμ
    have h1 : Y0 < Real.log (len μ) := by
      rw [Real.lt_log_iff_exp_lt (by have := len_ge_one hM hA μ; positivity)]
      exact lt_of_not_ge h
    rw [hη _ h1]; simp


lemma len_ge_two (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hA : B.toPlaces.HasBoundedNormMultiplicity) (μ : B.P →₀ ℕ) (hμ : μ ≠ 0) : 2 ≤ len μ := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hμ
  have h2 : 2 ≤ nm p := ((hM B.toPlaces hA).1 p).2.2.2
  have hk : 1 ≤ μ p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  unfold len Finsupp.prod
  calc 2 ≤ nm p ^ μ p := le_trans h2 (Nat.le_self_pow (by omega) _)
    _ ≤ ∏ q ∈ μ.support, nm q ^ μ q := by
      apply Finset.single_le_prod' (f := fun q => nm q ^ μ q) _ hp
      intro q _
      have : 2 ≤ nm q := ((hM B.toPlaces hA).1 q).2.2.2
      exact Nat.one_le_pow _ _ (by omega)

lemma len_zero : len (0 : B.P →₀ ℕ) = 1 := by simp [len]
lemma mono_zero (a : B.P → ℂ) : mono a (0 : B.P →₀ ℕ) = 1 := by simp [mono]

lemma ηP_eq (W : TowerWithFamilies B) (i : W.Fam) (x : ℝ) : ηP W i x = complexSmoothBump 1 1 1 (1 + x * lX W i) := by
  ext ν
  simp only [ηP, complexSmoothBump, kern, η₀]
  congr 3 <;> ring_nf

lemma ηP_zero_above (W : TowerWithFamilies B) (i : W.Fam) (x : ℝ) (ν : ℝ) (h : x * lX W i + 1 < ν) : ηP W i x ν = 0 := by
  rw [ηP_eq]; simp only [complexSmoothBump, kern]
  rw [smoothTransition.zero_of_nonpos (x := 1 + x * lX W i - 1 * ν) (by linarith)]; simp

lemma ηP_one (W : TowerWithFamilies B) (i : W.Fam) (x : ℝ) (ν : ℝ) (h0 : 0 ≤ ν) (h : ν ≤ x * lX W i) : ηP W i x ν = 1 := by
  rw [ηP_eq]; simp only [complexSmoothBump, kern]
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]; simp

def χ : ℝ → ℂ := complexSmoothBump 4 1 4 1

lemma χ_zero : χ 0 = 1 := by
  simp only [χ, complexSmoothBump, kern, mul_zero, zero_add, sub_zero, smoothTransition.one]; simp

lemma χ_van (ν : ℝ) (h : 1 / 4 ≤ ν) : χ ν = 0 := by
  simp only [χ, complexSmoothBump, kern]
  rw [smoothTransition.zero_of_nonpos (x := 1 - 4 * ν) (by linarith)]; simp

lemma act_op (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (W : TowerWithFamilies B) (hA : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (η η' : ℝ → ℂ) (Y0 : ℝ)
    (hint : Integrable (fun θ : ℝ => hat η (θ * I)))
    (hinv : ∀ ν : ℝ, ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat η (θ * I) = 2 * π * η ν)
    (hη : ∀ x, Y0 < x → η x = 0) (hη' : ∀ x, Y0 < x → η' x = 0) (hprod : ∀ x, 0 ≤ x → η' x * η x = η x)
    (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (z : W.Pt i) (u : ℂ) :
    act W i η Φ u z = op η (fun v => act W i η' Φ v z) u := by
  have h := isExponentialSumOnLine_action hM W hA i η Y0 hη Φ z u.re u rfl
  simp only at h
  rw [cutoffOperator_eq_sum_exp η hint hinv u.re _ _ _ _ (isExponentialSumOnLine_action hM W hA i η' Y0 hη' Φ z u.re) u rfl, h]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h0 : 0 ≤ Real.log (len μ) := Real.log_nonneg (by exact_mod_cast len_ge_one hM hA μ)
  conv_lhs => rw [← hprod _ h0]
  ring

lemma op_const (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (W : TowerWithFamilies B) (hA : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (η' : ℝ → ℂ) (Y0 : ℝ)
    (hY : 0 ≤ Y0) (hη' : ∀ x, Y0 < x → η' x = 0) (h1 : η' 0 = 1)
    (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (z : W.Pt i) (hc : MvPowerSeries.coeff 0 Φ z = 1) (u : ℂ) :
    op χ (fun v => act W i η' Φ v z) u = 1 := by
  rw [cutoffOperator_eq_sum_exp χ (kern_hat_int 4 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (kern_inv 4 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) u.re _ _ _ _
    (isExponentialSumOnLine_action hM W hA i η' Y0 hη' Φ z u.re) u rfl]
  rw [Finset.sum_eq_single (0 : B.P →₀ ℕ)]
  · simp [len_zero, mono_zero, h1, hc, χ_zero]
  · intro μ _ hμ
    have h2 := len_ge_two hM hA μ hμ
    have : 1 / 4 ≤ Real.log (len μ) := by
      have hl : Real.log 2 ≤ Real.log (len μ) := Real.log_le_log (by norm_num) (by exact_mod_cast h2)
      have := Real.log_two_gt_d9
      linarith
    rw [χ_van _ this]; ring
  · intro h
    exfalso; apply h
    simp only [Sfin, Set.Finite.mem_toFinset, Set.mem_setOf_eq, len_zero, Nat.cast_one]
    exact Real.one_le_exp hY

end ArtinGaloisProofs.CutoffOperatorEstimate
