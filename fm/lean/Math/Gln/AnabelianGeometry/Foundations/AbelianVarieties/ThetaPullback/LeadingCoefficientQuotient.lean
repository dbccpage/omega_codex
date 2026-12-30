import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientProduct
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace LaurentCoefficientDivision

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem sum_sup (Φ : C.Frm) (Z : C.Dv) (S : Finset C.CurvePlace₂) (hS : Z.support ⊆ S) (V : C.CurvePlace₂) :
    ∑ W ∈ Z.support with Φ.lt W V, Z W = ∑ W ∈ S with Φ.lt W V, Z W := by
  apply Finset.sum_subset (Finset.filter_subset_filter _ hS)
  intro W hW hW'
  simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hW hW'
  by_contra h
  exact hW' ⟨h, hW.2⟩

theorem leading_coefficient_add (Φ : C.Frm) (X Y : C.Dv) (V : C.CurvePlace₂) : Cv.sg Φ (X + Y) V = Cv.sg Φ X V * Cv.sg Φ Y V := by
  unfold Cv.sg
  rw [sum_sup Φ (X + Y) (X.support ∪ Y.support) Finsupp.support_add V,
    sum_sup Φ X (X.support ∪ Y.support) Finset.subset_union_left V,
    sum_sup Φ Y (X.support ∪ Y.support) Finset.subset_union_right V]
  rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero), ← Finset.sum_add_distrib]
  simp only [Finsupp.add_apply]

theorem leading_coefficient_ne_zero (Φ : C.Frm) (X : C.Dv) (V : C.CurvePlace₂) : Cv.sg Φ X V ≠ 0 := by
  unfold Cv.sg
  exact zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

theorem exact (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {n : ℤ} {f : C.F}
    (hf : V.1.valuation f ≤ V.1.valuation t ^ (-n)) (h0 : C.cf V t n f ≠ 0) :
    V.1.valuation f = V.1.valuation t ^ (-n) := by
  by_contra hne
  have hlt := lt_of_le_of_ne hf hne
  have t0 : V.1.valuation t ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V ht
  have h1 : V.1.valuation (f * t ^ n) < 1 := by
    rw [map_mul, map_zpow₀]
    have := mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 (zpow_ne_zero n t0))
    rwa [← zpow_add₀ t0, neg_add_cancel, zpow_zero] at this
  have h2 := ht.2 _ h1
  have h3 : V.1.valuation f ≤ V.1.valuation t ^ (-(n - 1)) := by
    rw [map_mul, map_zpow₀] at h2
    have := mul_le_mul' h2 (le_refl (V.1.valuation t ^ (-n)))
    rwa [mul_assoc, ← zpow_add₀ t0, add_neg_cancel, zpow_zero, mul_one, ← zpow_one_add₀ t0,
      show 1 + -n = -(n - 1) by ring] at this
  exact h0 (((hc V t ht).2.2.1 f (n - 1)).1 h3 n (by omega))

theorem valuation_div_le_and_laurentCoeff_div (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {n₀ n₁ : ℤ} {h₀ h₁ : C.F}
    (h0v : V.1.valuation h₀ ≤ V.1.valuation t ^ (-n₀)) (h0c : C.cf V t n₀ h₀ ≠ 0)
    (h1v : V.1.valuation h₁ ≤ V.1.valuation t ^ (-n₁)) :
    V.1.valuation (h₁ / h₀) ≤ V.1.valuation t ^ (-(n₁ - n₀)) ∧
      C.cf V t (n₁ - n₀) (h₁ / h₀) = C.cf V t n₁ h₁ / C.cf V t n₀ h₀ := by
  have hex := exact hc ht h0v h0c
  have hne : h₀ ≠ 0 := by
    intro hz; apply h0c; rw [hz]; exact LaurentCoefficientShift.laurentCoeff_zero₂ hc ht n₀
  have t0 : V.1.valuation t ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V ht
  have hv : V.1.valuation (h₁ / h₀) ≤ V.1.valuation t ^ (-(n₁ - n₀)) := by
    rw [map_div₀, hex, show -(n₁ - n₀) = -n₁ - -n₀ by ring, zpow_sub₀ t0]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' h1v le_rfl
  refine ⟨hv, ?_⟩
  have hm := LeadingCoefficientMul.laurentCoeff_mul hc ht (n₁ - n₀) n₀ (h₁ / h₀) h₀ hv h0v
  rw [div_mul_cancel₀ _ hne, sub_add_cancel] at hm
  rw [hm, mul_div_assoc, div_self h0c, mul_one]

end LaurentCoefficientDivision

end PadicSections.G.Mv
