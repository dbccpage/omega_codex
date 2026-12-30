import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.Lemmas

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def SquareLinearForms : Fin 6 → (Fin 6 → ℤ) :=
  ![![1, 1, 1, 0, 0, 0], ![1, -1, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 1, 1, -1, 0],
    ![0, 1, 0, 0, 0, 1], ![0, -1, -1, 1, 0, 1]]

def SquareExponents : Fin 6 → ℤ := ![1, 1, -1, -1, -1, -1]

theorem squareLinearForms_injective : Function.Injective SquareLinearForms := by
  unfold SquareLinearForms; decide

theorem squareExponents_ne_zero : ∀ k, SquareExponents k ≠ 0 := by
  unfold SquareExponents; decide

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem intLinearCombination_squareLinearForms (T : ThetaVarietyData K Ω) (X1 X2 a b e g : T.M) :
    T.intLinearCombination (SquareLinearForms 0) (Fin.cons X1 (Fin.cons X2 ![a, b, e, g])) = X1 + X2 + a ∧
    T.intLinearCombination (SquareLinearForms 1) (Fin.cons X1 (Fin.cons X2 ![a, b, e, g])) = X1 - X2 + b ∧
    T.intLinearCombination (SquareLinearForms 2) (Fin.cons X1 (Fin.cons X2 ![a, b, e, g])) = X1 + e ∧
    T.intLinearCombination (SquareLinearForms 3) (Fin.cons X1 (Fin.cons X2 ![a, b, e, g])) = X1 + (a + b - e) ∧
    T.intLinearCombination (SquareLinearForms 4) (Fin.cons X1 (Fin.cons X2 ![a, b, e, g])) = X2 + g ∧
    T.intLinearCombination (SquareLinearForms 5) (Fin.cons X1 (Fin.cons X2 ![a, b, e, g])) = -(X2 + (a - b - g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ThetaVarietyData.intLinearCombination, Fin.sum_univ_succ, SquareLinearForms] <;> abel

theorem theoremOfSquare_of (hQz : QuadraticProductRelation) (hC0 : C0) : TheoremOfSquare := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL a b e g ha hb he hg
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro hd
    have := Int.eq_one_of_dvd_one (by positivity) hd
    have : p = 1 := by exact_mod_cast this
    exact hp.one_lt.ne' this
  have hpm : ¬ (p : ℤ) ∣ -1 := fun hd => hp1 ((Int.dvd_neg).1 hd)
  have hB : ∀ j, T.IsFixedOverSubfield L (![a, b, e, g] j) := by
    intro j; fin_cases j
    · exact ha
    · exact hb
    · exact he
    · exact hg
  have hsum := fun (φ : (Fin 6 → ℤ) → ℤ → ℤ) => sum_weightedSingleSum squareLinearForms_injective squareExponents_ne_zero φ
  have H := product_sections_of_mixed_sums_eq_zero hQz hC0 hp hU T hT L hL ![a, b, e, g] (WeightedSingleSum SquareLinearForms SquareExponents) hB
    (by
      intro v hv
      rw [support_weightedSingleSum squareLinearForms_injective squareExponents_ne_zero, Finset.mem_image] at hv
      obtain ⟨k, _, rfl⟩ := hv
      fin_cases k <;> simp [SquareLinearForms, hp1, hpm])
    (by rw [hsum]; simp [Fin.sum_univ_succ, SquareLinearForms, SquareExponents])
    (by rw [hsum]; simp [Fin.sum_univ_succ, SquareLinearForms, SquareExponents])
    (by rw [hsum]; simp [Fin.sum_univ_succ, SquareLinearForms, SquareExponents])
    (by rw [hsum]; simp [Fin.sum_univ_succ, SquareLinearForms, SquareExponents])
    (by rw [hsum]; simp [Fin.sum_univ_succ, SquareLinearForms, SquareExponents])
    (by intro j; rw [hsum]; fin_cases j <;> simp [Fin.sum_univ_succ, SquareLinearForms, SquareExponents])
    (by intro j; rw [hsum]; fin_cases j <;> simp [Fin.sum_univ_succ, SquareLinearForms, SquareExponents])
  obtain ⟨ε, hε⟩ := hT.o3
  have R := ThetaVarietyData.isRationalPeriodicFunction_const_mul (T.prod T) ((ε : ℤ) : Ω) (intCast_mem L _) H
  refine ThetaVarietyData.isRationalPeriodicFunction_congr (T.prod T) R (fun X hX => ?_) (fun X => ?_)
  all_goals obtain ⟨v0, v1, v2, v3, v4, v5⟩ := intLinearCombination_squareLinearForms T X.1 X.2 a b e g
  · rw [prod_support_neg_weightedSingleSum squareLinearForms_injective squareExponents_ne_zero, Fin.prod_univ_six, v2, v3, v4, v5, hε]
    have hε0 : ((ε : ℤ) : Ω) ≠ 0 := by
      rcases Int.units_eq_one_or ε with h1 | h1 <;> simp [h1]
    have hX' : T.ϑ (X.1 + e) * T.ϑ (X.1 + (a + b - e)) * (T.ϑ (X.2 + g) * T.ϑ (X.2 + (a - b - g))) ≠ 0 := hX
    simp only [ne_eq, mul_eq_zero, not_or] at hX'
    simp [SquareExponents, hε0, hX']
  · show ((ε : ℤ) : Ω) * TwoVariableNet T (WeightedSingleSum SquareLinearForms SquareExponents) ![a, b, e, g] X = _
    unfold TwoVariableNet
    rw [prod_weightedSingleSum squareLinearForms_injective squareExponents_ne_zero, Fin.prod_univ_six, v0, v1, v2, v3, v4, v5, hε]
    rcases Int.units_eq_one_or ε with h1 | h1 <;>
      simp [h1, SquareExponents, zpow_neg, div_eq_mul_inv] <;> ring

end PadicSections.G.ZarhinThetaJacobians
