import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.LegendrePolynomialReduction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.FrobeniusApproximation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
section U
variable {S : Type} [NormedField S] [IsUltrametricDist S] {T : Subring S}

def LegendreWeightMonomial (w : ℕ) (x y : S) : S := if Even w then x ^ (w / 2) else y * x ^ ((w - 3) / 2)

theorem norm_sq_eq_norm_cube_on_legendre {t x y : S} (ht : ‖t‖ ≤ 1) (hy : y ^ 2 = x * (x - 1) * (x - t)) (hx : 1 < ‖x‖) :
    ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
  have h1 : ‖x - 1‖ = ‖x‖ := by
    rw [sub_eq_add_neg]; exact norm_add_eq_left_of_norm_lt₃ _ _ (by rw [norm_neg, norm_one]; exact hx)
  have h2 : ‖x - t‖ = ‖x‖ := by
    rw [sub_eq_add_neg]; exact norm_add_eq_left_of_norm_lt₃ _ _ (by rw [norm_neg]; exact lt_of_le_of_lt ht hx)
  rw [← norm_pow, hy, norm_mul, norm_mul, h1, h2]; ring

theorem lt_of_sq_lt_sq_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 < v ^ 2) : u < v := by nlinarith

theorem norm_mul_eval_sub_leading_term_lt (hT : ∀ c ∈ T, c ≠ 0 → ‖c‖ = 1) {B : Polynomial S} (hB : HasCoeffsInSubring T B) (hB0 : B ≠ 0)
    {t x y : S} (ht : ‖t‖ ≤ 1) (hy : y ^ 2 = x * (x - 1) * (x - t)) (hx : 1 < ‖x‖) :
    ‖y * B.eval x‖ ^ 2 = ‖x‖ ^ (2 * B.natDegree + 3) ∧
      ‖y * B.eval x - B.leadingCoeff * (y * x ^ B.natDegree)‖ < ‖y * B.eval x‖ := by
  obtain ⟨-, h2, h3⟩ := norm_eval_eq_pow_natDegree_of_one_lt hT hB hB0 hx
  have hy3 := norm_sq_eq_norm_cube_on_legendre ht hy hx
  have hypos : 0 < ‖y‖ := by
    have h0 : 0 < ‖x‖ ^ 3 := pow_pos (lt_trans zero_lt_one hx) 3
    rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy3; nlinarith
  refine ⟨?_, ?_⟩
  · rw [norm_mul, mul_pow, hy3, h3, ← pow_mul, ← pow_add]; ring_nf
  · have e : y * B.eval x - B.leadingCoeff * (y * x ^ B.natDegree) = y * (B.eval x - B.leadingCoeff * x ^ B.natDegree) := by ring
    rw [e, norm_mul, norm_mul y (B.eval x), h3]
    exact mul_lt_mul_of_pos_left h2 hypos

theorem norm_sub_legendreWeightMonomial_lt (hT : ∀ c ∈ T, c ≠ 0 → ‖c‖ = 1) {A B : Polynomial S} (hA : HasCoeffsInSubring T A)
    (hB : HasCoeffsInSubring T B) (hAB : A ≠ 0 ∨ B ≠ 0) {t : S} (ht : ‖t‖ ≤ 1) :
    ∃ (w : ℕ) (L : S), ‖L‖ = 1 ∧ ∀ x y : S, y ^ 2 = x * (x - 1) * (x - t) → 1 < ‖x‖ →
      ‖A.eval x + y * B.eval x‖ ^ 2 = ‖x‖ ^ w ∧
      ‖A.eval x + y * B.eval x - L * LegendreWeightMonomial w x y‖ < ‖A.eval x + y * B.eval x‖ := by
  have hMe : ∀ d : ℕ, ∀ x y : S, LegendreWeightMonomial (2 * d) x y = x ^ d := fun d x y => by
    simp [LegendreWeightMonomial]
  have hMo : ∀ d : ℕ, ∀ x y : S, LegendreWeightMonomial (2 * d + 3) x y = y * x ^ d := fun d x y => by
    have : ¬ Even (2 * d + 3) := by rw [Nat.not_even_iff_odd]; exact ⟨d + 1, by ring⟩
    simp only [LegendreWeightMonomial, if_neg this]; congr 2; omega
  by_cases hB0 : B = 0
  · have hA0 : A ≠ 0 := hAB.resolve_right (not_not.2 hB0)
    refine ⟨2 * A.natDegree, A.leadingCoeff, hT _ (hA _) (leadingCoeff_ne_zero.2 hA0), fun x y hy hx => ?_⟩
    obtain ⟨-, h2, h3⟩ := norm_eval_eq_pow_natDegree_of_one_lt hT hA hA0 hx
    rw [hB0, eval_zero, mul_zero, add_zero, hMe]
    exact ⟨by rw [h3, ← pow_mul]; ring_nf, h2.trans_eq h3.symm⟩
  by_cases hA0 : A = 0
  · refine ⟨2 * B.natDegree + 3, B.leadingCoeff, hT _ (hB _) (leadingCoeff_ne_zero.2 hB0), fun x y hy hx => ?_⟩
    rw [hA0, eval_zero, zero_add, hMo]
    exact norm_mul_eval_sub_leading_term_lt hT hB hB0 ht hy hx
  by_cases hd : B.natDegree + 2 ≤ A.natDegree
  · refine ⟨2 * A.natDegree, A.leadingCoeff, hT _ (hA _) (leadingCoeff_ne_zero.2 hA0), fun x y hy hx => ?_⟩
    obtain ⟨-, h2, h3⟩ := norm_eval_eq_pow_natDegree_of_one_lt hT hA hA0 hx
    obtain ⟨h4, -⟩ := norm_mul_eval_sub_leading_term_lt hT hB hB0 ht hy hx
    have hlt : ‖y * B.eval x‖ < ‖A.eval x‖ := by
      apply lt_of_sq_lt_sq_of_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [h4, h3, ← pow_mul]; exact pow_lt_pow_right₀ hx (by omega)
    have hF : ‖A.eval x + y * B.eval x‖ = ‖A.eval x‖ := norm_add_eq_left_of_norm_lt₃ _ _ hlt
    rw [hMe, hF, h3, ← pow_mul]
    refine ⟨by ring_nf, ?_⟩
    have e : A.eval x + y * B.eval x - A.leadingCoeff * x ^ A.natDegree =
        (A.eval x - A.leadingCoeff * x ^ A.natDegree) + y * B.eval x := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2 (by rw [← h3]; exact hlt))
  · refine ⟨2 * B.natDegree + 3, B.leadingCoeff, hT _ (hB _) (leadingCoeff_ne_zero.2 hB0), fun x y hy hx => ?_⟩
    obtain ⟨-, -, h3⟩ := norm_eval_eq_pow_natDegree_of_one_lt hT hA hA0 hx
    obtain ⟨h4, h5⟩ := norm_mul_eval_sub_leading_term_lt hT hB hB0 ht hy hx
    have hlt : ‖A.eval x‖ < ‖y * B.eval x‖ := by
      apply lt_of_sq_lt_sq_of_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [h4, h3, ← pow_mul]; exact pow_lt_pow_right₀ hx (by omega)
    have hF : ‖A.eval x + y * B.eval x‖ = ‖y * B.eval x‖ := by
      rw [add_comm]; exact norm_add_eq_left_of_norm_lt₃ _ _ hlt
    rw [hMo, hF]
    refine ⟨h4, ?_⟩
    have e : A.eval x + y * B.eval x - B.leadingCoeff * (y * x ^ B.natDegree) =
        (y * B.eval x - B.leadingCoeff * (y * x ^ B.natDegree)) + A.eval x := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h5 hlt)

theorem ratio_pole_or_near_constant (hT : ∀ c ∈ T, c ≠ 0 → ‖c‖ = 1) {A B A' B' : Polynomial S} (hA : HasCoeffsInSubring T A)
    (hB : HasCoeffsInSubring T B) (hA' : HasCoeffsInSubring T A') (hB' : HasCoeffsInSubring T B') {t : S} (ht : ‖t‖ ≤ 1) :
    (∃ m : ℕ, 1 ≤ m ∧ ∀ x y : S, y ^ 2 = x * (x - 1) * (x - t) → 1 < ‖x‖ → A'.eval x + y * B'.eval x ≠ 0 →
      ‖(A.eval x + y * B.eval x) / (A'.eval x + y * B'.eval x)‖ ^ 2 = ‖x‖ ^ m) ∨
    (∃ c : S, ‖c‖ ≤ 1 ∧ ∀ x y : S, y ^ 2 = x * (x - 1) * (x - t) → 1 < ‖x‖ → A'.eval x + y * B'.eval x ≠ 0 →
      ‖(A.eval x + y * B.eval x) / (A'.eval x + y * B'.eval x) - c‖ < 1) := by
  by_cases h0 : A = 0 ∧ B = 0
  · right; refine ⟨0, by simp, fun x y _ _ _ => ?_⟩
    rw [h0.1, h0.2]; simp
  by_cases h0' : A' = 0 ∧ B' = 0
  · right; refine ⟨0, by simp, fun x y _ _ hne => ?_⟩
    exact absurd (by rw [h0'.1, h0'.2]; simp) hne
  have hAB : A ≠ 0 ∨ B ≠ 0 := by tauto
  have hAB' : A' ≠ 0 ∨ B' ≠ 0 := by tauto
  obtain ⟨w, L, hL, hw⟩ := norm_sub_legendreWeightMonomial_lt hT hA hB hAB ht
  obtain ⟨w', L', hL', hw'⟩ := norm_sub_legendreWeightMonomial_lt hT hA' hB' hAB' ht
  rcases lt_trichotomy w' w with hlt | heq | hgt
  · left
    refine ⟨w - w', by omega, fun x y hy hx hne => ?_⟩
    obtain ⟨e1, -⟩ := hw x y hy hx
    obtain ⟨e2, -⟩ := hw' x y hy hx
    have hx0 : ‖x‖ ≠ 0 := by linarith
    rw [norm_div, div_pow, e1, e2, pow_sub₀ _ hx0 hlt.le, div_eq_mul_inv]
  · right
    refine ⟨L / L', by rw [norm_div, hL, hL', div_one], fun x y hy hx hne => ?_⟩
    obtain ⟨e1, d1⟩ := hw x y hy hx
    obtain ⟨e2, d2⟩ := hw' x y hy hx
    subst heq
    set F := A.eval x + y * B.eval x
    set F' := A'.eval x + y * B'.eval x
    set M := LegendreWeightMonomial w' x y
    have hFF : ‖F‖ = ‖F'‖ := by
      have : ‖F‖ ^ 2 = ‖F'‖ ^ 2 := by rw [e1, e2]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    have hL'0 : L' ≠ 0 := by intro h; rw [h, norm_zero] at hL'; exact zero_ne_one hL'
    have hpos : 0 < ‖F'‖ := norm_pos_iff.2 hne
    have e : F / F' - L / L' = ((F - L * M) * L' - L * (F' - L' * M)) / (F' * L') := by
      field_simp; ring
    rw [e, norm_div, norm_mul, hL', mul_one, div_lt_one hpos]
    refine lt_of_le_of_lt (norm_sub_le_max_of_ultrametric₂ _ _) (max_lt ?_ ?_)
    · rw [norm_mul, hL', mul_one, ← hFF]; exact d1
    · rw [norm_mul, hL, one_mul]; exact d2
  · right
    refine ⟨0, by simp, fun x y hy hx hne => ?_⟩
    obtain ⟨e1, -⟩ := hw x y hy hx
    obtain ⟨e2, -⟩ := hw' x y hy hx
    rw [sub_zero]
    apply lt_of_sq_lt_sq_of_nonneg (norm_nonneg _) zero_le_one
    rw [norm_div, div_pow, e1, e2, one_pow, div_lt_one (pow_pos (lt_trans zero_lt_one hx) _)]
    exact pow_lt_pow_right₀ hx hgt

end U
end PadicSections.G.LocalCurveModels
