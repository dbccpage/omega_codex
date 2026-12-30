import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.Logarithm
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.DiscRealMatrices
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.DiscCubicBound

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

set_option maxHeartbeats 4000000 in
theorem disc_expansion (g : ℕ) : ∃ (r₀ C : ℝ), 0 < r₀ ∧ ∀ X : Mat ℝ (g + g), IsInSymplecticLieAlgebra X → nm X ≤ 1 →
    ∃ A B : Mat ℝ (g + g), Aᵀ = A ∧ Bᵀ = B ∧ nm A ≤ C ∧ nm B ≤ C ∧ ∀ (z : ℂ) (s Z : Mat ℝ (g + g)),
      ‖z‖ ≤ r₀ → IsSymplecticMatrix s → Sim (NormedSpace.exp (z • cx X)) (cx s) →
      Z = z.re • sym X + z.im • (StandardAlternatingMatrix₂ ℝ g * sym X) + (z ^ 2).re • A + (z ^ 2).im • B →
      nm (sᵀ * s - (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) ≤ C * ‖z‖ ^ 3 ∧
      nm ((sᵀ * s)⁻¹ - (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) ≤ C * ‖z‖ ^ 3 := by
  obtain ⟨e, he⟩ : ∃ e, e = nm (StandardAlternatingMatrix₂ ℝ g) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = nm (1 : Mat ℝ (g + g)) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := he ▸ matrixNorm_nonneg₅ _
  have hm0 : 0 ≤ m := hm ▸ matrixNorm_nonneg₅ _
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + m + e) ^ 3 := ⟨_, rfl⟩
  have hw1 : 1 ≤ 1 + m + e := by linarith
  have hc1 : 1 ≤ c := hc ▸ one_le_pow₀ hw1
  have hwc : 1 + m + e ≤ c := hc ▸ le_self_pow₀ hw1 (by norm_num)
  have hc0 : 0 < c := by linarith
  have hee : e * e * (1 + e) ≤ c := by
    have h1 : e ≤ 1 + m + e := by linarith
    have h2 : 1 + e ≤ 1 + m + e := by linarith
    calc e * e * (1 + e) ≤ (1 + m + e) * (1 + m + e) * (1 + m + e) :=
          mul_le_mul (mul_le_mul h1 h1 he0 (by linarith)) h2 (by linarith)
            (mul_nonneg (by linarith) (by linarith))
      _ = c := by rw [hc]; ring
  refine ⟨1 / (10 * c), 2 * (50 * c ^ 3 + c * (m + 14)) + e + 1, div_pos one_pos (by linarith), ?_⟩
  intro X hX hX1
  have hEE : StandardAlternatingMatrix₂ ℝ g * StandardAlternatingMatrix₂ ℝ g = -1 := symplecticForm_mul_self
  have hEX : StandardAlternatingMatrix₂ ℝ g * X = -(Xᵀ * StandardAlternatingMatrix₂ ℝ g) := by
    rw [eq_neg_iff_add_eq_zero, add_comm (StandardAlternatingMatrix₂ ℝ g * X)]; exact hX
  have hEXt : StandardAlternatingMatrix₂ ℝ g * Xᵀ = -(X * StandardAlternatingMatrix₂ ℝ g) := by
    have h := hX.transpose; unfold IsInSymplecticLieAlgebra at h; rw [transpose_transpose] at h
    rw [eq_neg_iff_add_eq_zero, add_comm (StandardAlternatingMatrix₂ ℝ g * Xᵀ)]; exact h
  obtain ⟨K, hK⟩ : ∃ K : Mat ℝ (g + g), K = (1 / 2 : ℝ) • (X - Xᵀ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Mat ℝ (g + g), P = sym X := ⟨_, rfl⟩
  have hPe : P = (1 / 2 : ℝ) • (X + Xᵀ) := by rw [hP]; rfl
  obtain ⟨A, hA⟩ : ∃ A : Mat ℝ (g + g), A = (1 / 2 : ℝ) • (P * K - K * P) := ⟨_, rfl⟩
  have hKP : K + P = X := by rw [hK, hPe]; module
  have hEK : StandardAlternatingMatrix₂ ℝ g * K = K * StandardAlternatingMatrix₂ ℝ g := by
    rw [hK, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hEX, hEXt]; module
  have hEP : StandardAlternatingMatrix₂ ℝ g * P = -(P * StandardAlternatingMatrix₂ ℝ g) := by
    rw [hPe, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hEX, hEXt]; module
  have hKt : Kᵀ = -K := by rw [hK, transpose_smul, transpose_sub, transpose_transpose]; module
  have hPt : Pᵀ = P := by rw [hPe, transpose_smul, transpose_add, transpose_transpose, add_comm Xᵀ X]
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have hXt1 : nm Xᵀ ≤ 1 := (matrixNorm_transpose X).le.trans hX1
  have hnK : nm K ≤ 1 := by
    have h := entryNorm_smul_le_of_le (1 / 2 : ℝ) (entryNorm_sub_le_of_le hX1 hXt1)
    rw [habs] at h; rw [hK]; linarith
  have hnP : nm P ≤ 1 := by
    have h := entryNorm_smul_le_of_le (1 / 2 : ℝ) (entryNorm_add_le_of_le hX1 hXt1)
    rw [habs] at h; rw [hPe]; linarith
  have hnA : nm A ≤ 1 := by
    have h := entryNorm_smul_le_of_le (1 / 2 : ℝ)
      (entryNorm_sub_le_of_le (entryNorm_mul_le_of_le hnP hnK) (entryNorm_mul_le_of_le hnK hnP))
    rw [habs] at h; rw [hA]; linarith
  have hAt : Aᵀ = A := by
    rw [hA, transpose_smul, transpose_sub, transpose_mul, transpose_mul, hKt, hPt]
    simp only [Matrix.neg_mul, Matrix.mul_neg]; module
  have hEA0 : StandardAlternatingMatrix₂ ℝ g * A + A * StandardAlternatingMatrix₂ ℝ g = (1 / 2 : ℝ) • ((StandardAlternatingMatrix₂ ℝ g * P + P * StandardAlternatingMatrix₂ ℝ g) * K -
      P * (StandardAlternatingMatrix₂ ℝ g * K - K * StandardAlternatingMatrix₂ ℝ g) - (StandardAlternatingMatrix₂ ℝ g * K - K * StandardAlternatingMatrix₂ ℝ g) * P -
      K * (StandardAlternatingMatrix₂ ℝ g * P + P * StandardAlternatingMatrix₂ ℝ g)) := by
    rw [hA]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
    module
  have hEP0 : StandardAlternatingMatrix₂ ℝ g * P + P * StandardAlternatingMatrix₂ ℝ g = 0 := by rw [hEP, neg_add_cancel]
  have hEK0 : StandardAlternatingMatrix₂ ℝ g * K - K * StandardAlternatingMatrix₂ ℝ g = 0 := by rw [hEK, sub_self]
  rw [hEP0, hEK0] at hEA0
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero] at hEA0
  have hEA : StandardAlternatingMatrix₂ ℝ g * A = -(A * StandardAlternatingMatrix₂ ℝ g) := eq_neg_of_add_eq_zero_left hEA0
  have hC1 : 1 ≤ 2 * (50 * c ^ 3 + c * (m + 14)) + e + 1 := by
    nlinarith [pow_nonneg hc0.le 3, mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ m + 14)]
  refine ⟨A, StandardAlternatingMatrix₂ ℝ g * A, hAt, ?_, ?_, ?_, ?_⟩
  · rw [transpose_mul, hAt, symplecticForm_transpose, Matrix.mul_neg, hEA]
  · linarith
  · have h := entryNorm_mul_le_of_le he.symm.le hnA
    nlinarith [pow_nonneg hc0.le 3, mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ m + 14)]
  intro z s Z hz hs hSim hZ
  rw [← hP] at hZ
  obtain ⟨t, ht⟩ : ∃ t, t = ‖z‖ := ⟨_, rfl⟩
  rw [← ht] at hz ⊢
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg z
  have hct : c * t ≤ 1 / 10 := by
    calc c * t ≤ c * (1 / (10 * c)) := mul_le_mul_of_nonneg_left hz hc0.le
      _ = 1 / 10 := by field_simp
  have ht1 : t ≤ 1 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u : Mat ℝ (g + g), u = z.re • (1 : Mat ℝ (g + g)) + z.im • StandardAlternatingMatrix₂ ℝ g :=
    ⟨_, rfl⟩
  have huK : u * K = K * u := by
    rw [hu, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hEK]
  have hEu : StandardAlternatingMatrix₂ ℝ g * u = u * StandardAlternatingMatrix₂ ℝ g := by
    rw [hu, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hnu : nm u ≤ c * t := by
    have h := entryNorm_add_le_of_le (entryNorm_smul_le_of_le z.re (le_refl (nm (1 : Mat ℝ (g + g)))))
      (entryNorm_smul_le_of_le z.im (le_refl (nm (StandardAlternatingMatrix₂ ℝ g))))
    rw [← hm, ← he] at h
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.abs_im_le_norm z
    rw [← ht] at h1 h2
    rw [hu]; refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h1 hm0, mul_le_mul_of_nonneg_right h2 he0,
      mul_le_mul_of_nonneg_right hwc ht0]
  have huu : u * u = (z ^ 2).re • (1 : Mat ℝ (g + g)) + (z ^ 2).im • StandardAlternatingMatrix₂ ℝ g := by
    rw [hu]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hEE, smul_smul]
    rw [sq, Complex.mul_re, Complex.mul_im]
    module
  have hZ' : Z = u * P + u * u * A := by
    rw [hZ, huu, hu]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    abel
  have hY : nm (z • cx X) ≤ t := by
    have h := nm_smul z (cx X)
    rw [matrixNorm_complexify, ← ht] at h
    nlinarith
  obtain ⟨Err, hErr⟩ : ∃ Err : Mat ℂ (g + g), Err = NormedSpace.exp (z • cx X) - 1 - z • cx X -
      (1 / 2 : ℂ) • ((z • cx X) * (z • cx X)) := ⟨_, rfl⟩
  have hnErr : nm Err ≤ t ^ 3 := by
    rw [hErr]
    exact (entryNorm_exp_sub_quadratic_le (hY.trans ht1)).trans (pow_le_pow_left₀ (matrixNorm_nonneg₅ _) hY 3)
  have hYY : (1 / 2 : ℂ) • ((z • cx X) * (z • cx X)) = (z * z / 2) • cx (X * X) := by
    rw [complexifyMatrix_mul₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; ring
  have hT : NormedSpace.exp (z • cx X) = 1 + z • cx X + (z * z / 2) • cx (X * X) + Err := by
    rw [hErr, ← hYY]; abel
  have hw2 : (z * z / 2).re • (1 : Mat ℝ (g + g)) + (z * z / 2).im • StandardAlternatingMatrix₂ ℝ g =
      (1 / 2 : ℝ) • (u * u) := by
    rw [huu, sq]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, smul_add, smul_smul]
    module
  have hR : realRowSpaceMatrix (NormedSpace.exp (z • cx X)) =
      1 + u * (K + P) + (1 / 2 : ℝ) • (u * u * ((K + P) * (K + P))) + realRowSpaceMatrix Err := by
    rw [hT, realRowSpaceMatrix_add, realRowSpaceMatrix_add, realRowSpaceMatrix_add, realRowSpaceMatrix_one, realRowSpaceMatrix_smul_complexify,
      realRowSpaceMatrix_smul_complexify, hw2, ← hu, hKP, Matrix.smul_mul]
  obtain ⟨A₀, -, hv⟩ := hSim
  have hsdet : IsUnit s.det := (Matrix.isUnit_iff_isUnit_det s).mp hs.isUnit
  have hss : s * s⁻¹ = 1 := Matrix.mul_nonsing_inv s hsdet
  have hs's : s⁻¹ * s = 1 := Matrix.nonsing_inv_mul s hsdet
  obtain ⟨U, hU⟩ : ∃ U : Mat ℝ (g + g), U = realRowSpaceMatrix (NormedSpace.exp (z • cx X)) * s⁻¹ :=
    ⟨_, rfl⟩
  have hvU : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx U = A₀ * NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) := by
    rw [hU, complexifyMatrix_mul₂, ← Matrix.mul_assoc, basePeriodMatrix_mul_realRowSpaceMatrix, hv, Matrix.mul_assoc, Matrix.mul_assoc,
      ← complexifyMatrix_mul₂, hss, complexify_one_even, Matrix.mul_one]
  have hUE : U * StandardAlternatingMatrix₂ ℝ g = StandardAlternatingMatrix₂ ℝ g * U := by
    rw [← sub_eq_zero]
    apply eq_zero_of_basePeriodMatrix_mul_complexify
    rw [complexify_sub_even, complexifyMatrix_mul₂, complexifyMatrix_mul₂, complexify_symplecticMatrix, Matrix.mul_sub, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hvU, Matrix.mul_assoc A₀, basePeriodMatrix_mul_symplecticMatrix, Matrix.smul_mul, hvU,
      Matrix.mul_smul, sub_self]
  have hRU : realRowSpaceMatrix (NormedSpace.exp (z • cx X)) = U * s := by
    rw [hU, Matrix.mul_assoc, hs's, Matrix.mul_one]
  have hsE : s * StandardAlternatingMatrix₂ ℝ g * sᵀ = StandardAlternatingMatrix₂ ℝ g := by
    have h := hs.transpose; unfold IsSymplecticMatrix at h; rwa [transpose_transpose] at h
  have hREQ : realRowSpaceMatrix (NormedSpace.exp (z • cx X)) * StandardAlternatingMatrix₂ ℝ g * (sᵀ * s) =
      StandardAlternatingMatrix₂ ℝ g * realRowSpaceMatrix (NormedSpace.exp (z • cx X)) := by
    rw [hRU]
    calc U * s * StandardAlternatingMatrix₂ ℝ g * (sᵀ * s) = U * (s * StandardAlternatingMatrix₂ ℝ g * sᵀ) * s := by
          simp only [Matrix.mul_assoc]
      _ = StandardAlternatingMatrix₂ ℝ g * (U * s) := by rw [hsE, hUE, Matrix.mul_assoc]
  have hQsp : IsSymplecticMatrix (sᵀ * s) := hs.transpose.mul hs
  have hQt : (sᵀ * s)ᵀ = sᵀ * s := by rw [transpose_mul, transpose_transpose]
  have hQinv : (sᵀ * s)⁻¹ = alternatingConjugation (sᵀ * s) := by
    rw [hQsp.inv_eq, hQt]; rfl
  have hQdet : IsUnit (sᵀ * s).det := (Matrix.isUnit_iff_isUnit_det _).mp hQsp.isUnit
  have hRQ' : realRowSpaceMatrix (NormedSpace.exp (z • cx X)) * (sᵀ * s)⁻¹ =
      alternatingConjugation (realRowSpaceMatrix (NormedSpace.exp (z • cx X))) := by
    rw [hQinv]; unfold alternatingConjugation
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hREQ]
  have hRbQ : alternatingConjugation (realRowSpaceMatrix (NormedSpace.exp (z • cx X))) * (sᵀ * s) =
      realRowSpaceMatrix (NormedSpace.exp (z • cx X)) := by
    rw [← hRQ', Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQdet, Matrix.mul_one]
  have hphiK : alternatingConjugation K = K := alternatingConjugation_of_commute hEK
  have hphiP : alternatingConjugation P = -P := alternatingConjugation_of_anticommute hEP
  have hphiu : alternatingConjugation u = u := alternatingConjugation_of_commute hEu
  have hphiR : alternatingConjugation (realRowSpaceMatrix (NormedSpace.exp (z • cx X))) = 1 + u * (K - P) +
      (1 / 2 : ℝ) • (u * u * ((K - P) * (K - P))) + alternatingConjugation (realRowSpaceMatrix Err) := by
    rw [hR]
    simp only [alternatingConjugation_add, alternatingConjugation_mul, alternatingConjugation_smul, alternatingConjugation_one, hphiK, hphiP, hphiu,
      ← sub_eq_add_neg]
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have hrho : nm (realRowSpaceMatrix Err) ≤ (1 + e) * t ^ 3 :=
    (entryNorm_realRowSpaceMatrix_le Err).trans (by rw [← he]; exact mul_le_mul_of_nonneg_left hnErr (by linarith))
  have hnEr : nm (realRowSpaceMatrix Err) ≤ c * t ^ 3 :=
    hrho.trans (mul_le_mul_of_nonneg_right (by linarith) ht3)
  have hnEb : nm (alternatingConjugation (realRowSpaceMatrix Err)) ≤ c * t ^ 3 := by
    have h := entryNorm_alternatingConjugation_le (realRowSpaceMatrix Err)
    rw [← he] at h
    have h2 : e * nm (realRowSpaceMatrix Err) * e ≤ e * ((1 + e) * t ^ 3) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho he0) he0
    have h4 : e * ((1 + e) * t ^ 3) * e = e * e * (1 + e) * t ^ 3 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hee ht3]
  have h1 := norm_sub_quadratic_le_cubic c t hc1 ht0 hct u K P A Z (realRowSpaceMatrix Err) (alternatingConjugation (realRowSpaceMatrix Err))
    (sᵀ * s) huK hnu hnK hnP hA hZ' hnEr hnEb (by rw [← hphiR, hRbQ, hR])
  have h2 := norm_sub_quadratic_le_cubic c t hc1 ht0 hct u K (-P) (-A) (-Z) (alternatingConjugation (realRowSpaceMatrix Err))
    (realRowSpaceMatrix Err) (sᵀ * s)⁻¹ huK hnu hnK (by rw [entryNorm_neg_realMatrix]; exact hnP)
    (by rw [hA]; simp only [Matrix.neg_mul, Matrix.mul_neg]; module)
    (by rw [hZ']; simp only [Matrix.mul_neg]; abel) hnEb hnEr
    (by rw [sub_neg_eq_add, ← sub_eq_add_neg, ← hR, hRQ', hphiR])
  rw [neg_mul_neg, smul_neg, ← sub_eq_add_neg] at h2
  rw [← hm] at h1 h2
  have hfin : 2 * (50 * c ^ 3 + c * (m + 14)) * t ^ 3 ≤
      (2 * (50 * c ^ 3 + c * (m + 14)) + e + 1) * t ^ 3 := by nlinarith
  exact ⟨h1.trans hfin, h2.trans hfin⟩

end MumfordTateTateForms
