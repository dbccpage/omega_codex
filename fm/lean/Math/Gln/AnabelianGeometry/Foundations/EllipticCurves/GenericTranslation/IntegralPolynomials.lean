import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.UnitValues
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

section Q
variable {S : Type} [NormedField S] [IsUltrametricDist S]

def HasIntegralCoeffs₂ (P : S[X]) : Prop := ∀ n, ‖P.coeff n‖ ≤ 1

theorem hasIntegralCoeffs_C {a : S} (h : ‖a‖ ≤ 1) : HasIntegralCoeffs₂ (C a) := fun n => by
  rw [coeff_C]
  split_ifs
  · exact h
  · rw [norm_zero]; exact zero_le_one

theorem hasIntegralCoeffs_X₂ : HasIntegralCoeffs₂ (X : S[X]) := fun n => by
  rw [coeff_X]
  split_ifs <;> simp

theorem hasIntegralCoeffs_add {P Q : S[X]} (hP : HasIntegralCoeffs₂ P) (hQ : HasIntegralCoeffs₂ Q) : HasIntegralCoeffs₂ (P + Q) := fun n => by
  rw [coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP n) (hQ n))

theorem hasIntegralCoeffs_sub {P Q : S[X]} (hP : HasIntegralCoeffs₂ P) (hQ : HasIntegralCoeffs₂ Q) : HasIntegralCoeffs₂ (P - Q) := fun n => by
  rw [coeff_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP n) (by rw [norm_neg]; exact hQ n))

theorem hasIntegralCoeffs_mul {P Q : S[X]} (hP : HasIntegralCoeffs₂ P) (hQ : HasIntegralCoeffs₂ Q) : HasIntegralCoeffs₂ (P * Q) :=
  norm_coeff_mul_le_one₅ P Q hP hQ

theorem hasIntegralCoeffs_pow {P : S[X]} (hP : HasIntegralCoeffs₂ P) (n : ℕ) : HasIntegralCoeffs₂ (P ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← C_1]; exact hasIntegralCoeffs_C norm_one.le
  | succ k ih => rw [pow_succ]; exact hasIntegralCoeffs_mul ih hP

def ScaledLegendreCubic (la κ : S) : S[X] := C κ * X ^ 3 + C (-(κ * (1 + la))) * X ^ 2 + C (κ * la) * X + C 0

def QuadraticSqSubLegendreCubic (la α β γ κ : S) : S[X] := (C α * X ^ 2 + C β * X + C γ) ^ 2 - ScaledLegendreCubic la κ

def CubicSqSubLegendreCubic (la b₂ b₁ b₀ κ : S) : S[X] := (C 1 * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) ^ 2 - ScaledLegendreCubic la κ

theorem eval_scaledLegendreCubic (la κ m : S) : (ScaledLegendreCubic la κ).eval m = κ * (m * (m - 1) * (m - la)) := by
  simp [ScaledLegendreCubic]
  ring

theorem eval_quadraticSqSubLegendreCubic (la α β γ κ m : S) :
    (QuadraticSqSubLegendreCubic la α β γ κ).eval m = (α * m ^ 2 + β * m + γ) ^ 2 - κ * (m * (m - 1) * (m - la)) := by
  rw [QuadraticSqSubLegendreCubic, eval_sub, eval_scaledLegendreCubic]
  simp

theorem eval_cubicSqSubLegendreCubic (la b₂ b₁ b₀ κ m : S) :
    (CubicSqSubLegendreCubic la b₂ b₁ b₀ κ).eval m = (m ^ 3 + b₂ * m ^ 2 + b₁ * m + b₀) ^ 2 - κ * (m * (m - 1) * (m - la)) := by
  rw [CubicSqSubLegendreCubic, eval_sub, eval_scaledLegendreCubic]
  simp

theorem hasIntegralCoeffs_scaledLegendreCubic {la κ : S} (hla : ‖la‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) : HasIntegralCoeffs₂ (ScaledLegendreCubic la κ) := by
  have h1 : ‖1 + la‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le hla)
  have h2 : ‖-(κ * (1 + la))‖ ≤ 1 := by
    rw [norm_neg, norm_mul]; exact mul_le_one₀ hκ (norm_nonneg _) h1
  have h3 : ‖κ * la‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hκ (norm_nonneg _) hla
  unfold ScaledLegendreCubic
  refine hasIntegralCoeffs_add (hasIntegralCoeffs_add (hasIntegralCoeffs_add ?_ ?_) ?_) (hasIntegralCoeffs_C (by simp))
  · exact hasIntegralCoeffs_mul (hasIntegralCoeffs_C hκ) (hasIntegralCoeffs_pow hasIntegralCoeffs_X₂ 3)
  · exact hasIntegralCoeffs_mul (hasIntegralCoeffs_C h2) (hasIntegralCoeffs_pow hasIntegralCoeffs_X₂ 2)
  · exact hasIntegralCoeffs_mul (hasIntegralCoeffs_C h3) hasIntegralCoeffs_X₂

theorem quadraticSqSubLegendreCubic_unit_leadingCoeff {la α β γ κ : S} (hla : ‖la‖ ≤ 1) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hγ : ‖γ‖ ≤ 1)
    (hκ : ‖κ‖ = 1) (hc : ‖α‖ = 1 ∨ α = 0) :
    0 < (QuadraticSqSubLegendreCubic la α β γ κ).natDegree ∧ ‖(QuadraticSqSubLegendreCubic la α β γ κ).leadingCoeff‖ = 1 ∧
      HasIntegralCoeffs₂ (QuadraticSqSubLegendreCubic la α β γ κ) := by
  have hκ0 : κ ≠ 0 := fun h => by rw [h, norm_zero] at hκ; exact zero_ne_one hκ
  have hI : HasIntegralCoeffs₂ (QuadraticSqSubLegendreCubic la α β γ κ) := by
    unfold QuadraticSqSubLegendreCubic
    refine hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_add (hasIntegralCoeffs_add ?_ ?_) (hasIntegralCoeffs_C hγ)) 2)
      (hasIntegralCoeffs_scaledLegendreCubic hla hκ.le)
    · exact hasIntegralCoeffs_mul (hasIntegralCoeffs_C hα) (hasIntegralCoeffs_pow hasIntegralCoeffs_X₂ 2)
    · exact hasIntegralCoeffs_mul (hasIntegralCoeffs_C hβ) hasIntegralCoeffs_X₂
  have hg3 : (ScaledLegendreCubic la κ).natDegree = 3 := natDegree_cubic hκ0
  have hgl : (ScaledLegendreCubic la κ).leadingCoeff = κ := leadingCoeff_cubic hκ0
  unfold QuadraticSqSubLegendreCubic at hI ⊢
  refine ⟨?_, ?_, hI⟩ <;> rcases hc with h1 | h0
  · have hα0 : α ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
    have hB2 := natDegree_quadratic (b := β) (c := γ) hα0
    have hB0 : C α * X ^ 2 + C β * X + C γ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hB2]; omega)
    have hsq : ((C α * X ^ 2 + C β * X + C γ) ^ 2).natDegree = 4 := by rw [sq, natDegree_mul hB0 hB0, hB2]
    have hlt : (ScaledLegendreCubic la κ).natDegree < ((C α * X ^ 2 + C β * X + C γ) ^ 2).natDegree := by rw [hg3, hsq]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hsq]; omega
  · subst h0
    have hB : (C 0 * X ^ 2 + C β * X + C γ : S[X]).natDegree ≤ 1 := by
      simp only [map_zero, zero_mul, zero_add]; exact natDegree_linear_le
    have hsq : ((C 0 * X ^ 2 + C β * X + C γ : S[X]) ^ 2).natDegree ≤ 2 := natDegree_pow_le.trans (by omega)
    have hlt : ((C 0 * X ^ 2 + C β * X + C γ : S[X]) ^ 2).natDegree < (ScaledLegendreCubic la κ).natDegree := by rw [hg3]; omega
    rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hg3]; omega
  · have hα0 : α ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
    have hB2 := natDegree_quadratic (b := β) (c := γ) hα0
    have hBl := leadingCoeff_quadratic (b := β) (c := γ) hα0
    have hB0 : C α * X ^ 2 + C β * X + C γ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hB2]; omega)
    have hsq : ((C α * X ^ 2 + C β * X + C γ) ^ 2).natDegree = 4 := by rw [sq, natDegree_mul hB0 hB0, hB2]
    have hlt : (ScaledLegendreCubic la κ).natDegree < ((C α * X ^ 2 + C β * X + C γ) ^ 2).natDegree := by rw [hg3, hsq]; omega
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), sq, leadingCoeff_mul, hBl, norm_mul, h1, one_mul]
  · subst h0
    have hB : (C 0 * X ^ 2 + C β * X + C γ : S[X]).natDegree ≤ 1 := by
      simp only [map_zero, zero_mul, zero_add]; exact natDegree_linear_le
    have hsq : ((C 0 * X ^ 2 + C β * X + C γ : S[X]) ^ 2).natDegree ≤ 2 := natDegree_pow_le.trans (by omega)
    have hlt : ((C 0 * X ^ 2 + C β * X + C γ : S[X]) ^ 2).natDegree < (ScaledLegendreCubic la κ).natDegree := by rw [hg3]; omega
    rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt), hgl, norm_neg, hκ]

theorem cubicSqSubLegendreCubic_unit_leadingCoeff {la b₂ b₁ b₀ κ : S} (hla : ‖la‖ ≤ 1) (h2 : ‖b₂‖ ≤ 1) (h1 : ‖b₁‖ ≤ 1) (h0 : ‖b₀‖ ≤ 1)
    (hκ : ‖κ‖ ≤ 1) :
    0 < (CubicSqSubLegendreCubic la b₂ b₁ b₀ κ).natDegree ∧ ‖(CubicSqSubLegendreCubic la b₂ b₁ b₀ κ).leadingCoeff‖ = 1 ∧
      HasIntegralCoeffs₂ (CubicSqSubLegendreCubic la b₂ b₁ b₀ κ) := by
  have hB3 := natDegree_cubic (b := b₂) (c := b₁) (d := b₀) (one_ne_zero : (1 : S) ≠ 0)
  have hBl := leadingCoeff_cubic (b := b₂) (c := b₁) (d := b₀) (one_ne_zero : (1 : S) ≠ 0)
  have hB0 : C 1 * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hB3]; omega)
  have hsq : ((C 1 * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) ^ 2).natDegree = 6 := by
    rw [sq, natDegree_mul hB0 hB0, hB3]
  have hlt : (ScaledLegendreCubic la κ).natDegree < ((C 1 * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) ^ 2).natDegree := by
    rw [hsq]; exact lt_of_le_of_lt natDegree_cubic_le (by omega)
  unfold CubicSqSubLegendreCubic
  refine ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hsq]; omega, ?_, ?_⟩
  · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), sq, leadingCoeff_mul, hBl]; simp
  · refine hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_add (hasIntegralCoeffs_add (hasIntegralCoeffs_add ?_ ?_) ?_) (hasIntegralCoeffs_C h0)) 2)
      (hasIntegralCoeffs_scaledLegendreCubic hla hκ)
    · exact hasIntegralCoeffs_mul (hasIntegralCoeffs_C (by simp)) (hasIntegralCoeffs_pow hasIntegralCoeffs_X₂ 3)
    · exact hasIntegralCoeffs_mul (hasIntegralCoeffs_C h2) (hasIntegralCoeffs_pow hasIntegralCoeffs_X₂ 2)
    · exact hasIntegralCoeffs_mul (hasIntegralCoeffs_C h1) hasIntegralCoeffs_X₂

theorem X_sub_C_unit_leadingCoeff {c : S} (hc : ‖c‖ ≤ 1) :
    0 < (X - C c).natDegree ∧ ‖(X - C c).leadingCoeff‖ = 1 ∧ HasIntegralCoeffs₂ (X - C c) := by
  refine ⟨by rw [natDegree_X_sub_C]; omega, by rw [leadingCoeff_X_sub_C, norm_one], hasIntegralCoeffs_sub hasIntegralCoeffs_X₂ (hasIntegralCoeffs_C hc)⟩
end Q

end PadicSections.G.LocalCurveModels
