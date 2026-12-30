import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Reduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

private lemma hPlace_valuation_algebraMap_of_ne_zero {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]
    (P : HPlace k K₁) (a : k) (ha : a ≠ 0) : P.1.valuation (algebraMap k K₁ a) = 1 := by
  have h1 : P.1.valuation (algebraMap k K₁ a) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 a)
  have h2 : P.1.valuation (algebraMap k K₁ a⁻¹) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 a⁻¹)
  have h3 : P.1.valuation (algebraMap k K₁ a) * P.1.valuation (algebraMap k K₁ a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  apply le_antisymm h1
  by_contra hlt
  push Not at hlt
  have : P.1.valuation (algebraMap k K₁ a) * P.1.valuation (algebraMap k K₁ a⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

private lemma eq_zero_of_vValAt_zero {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]
    (P : HPlace k K₁) (a : k) (h : VValAt P 0 a) : a = 0 := by
  by_contra ha
  unfold VValAt at h
  rw [zero_sub, Valuation.map_neg, hPlace_valuation_algebraMap_of_ne_zero P a ha] at h
  exact lt_irrefl _ h

private lemma ev_ne_zero_of_bihomogeneousRelationHypotheses {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]
    (D : E2Data k K₁) (hD : BihomogeneousRelationHypotheses D) : D.ev ≠ 0 := by
  intro h0
  have hall : (Set.univ : Set (HPlace k K₁)) ⊆
      {P | ¬ (E2RedAt P D.ev (D.reducedPolynomial P) ∧ D.reducedPolynomial P ≠ 0)} := by
    intro P _ hP
    apply hP.2
    ext d
    have := hP.1 d
    rw [h0, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    rw [CompatibilityTheory.MvPolynomial.coeff_zero]
    exact eq_zero_of_vValAt_zero P _ this
  exact hD.net ((hD.evaluation_property.subset hall).subset (Set.subset_univ _))

theorem denominatorProductNeZero_holds : PadicSections.G.DenominatorProductNeZero := by
  intro k K₁ _ _ _ _ _ D hD
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 3) (algebraMap k K₁)) :=
    MvPolynomial.map_injective _ (algebraMap k K₁).injective
  have hDe : MvPolynomial.map (algebraMap k K₁) D.De ≠ 0 := by
    intro h
    apply hD.Poly_ne_zero₂
    apply hinj
    rw [h, map_zero]
  have hl : ∀ q : MvPolynomial (Fin 3) K₁, q ≠ 0 →
      MvPolynomial.rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) q ≠ 0 := by
    intro q hq h
    apply hq
    apply MvPolynomial.rename_injective _ Sum.inl_injective
    rw [h, map_zero]
  have hr : ∀ q : MvPolynomial (Fin 3) K₁, q ≠ 0 →
      MvPolynomial.rename (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) q ≠ 0 := by
    intro q hq h
    apply hq
    apply MvPolynomial.rename_injective _ Sum.inr_injective
    rw [h, map_zero]
  unfold NetDenominatorProduct
  exact mul_ne_zero (mul_ne_zero (hl _ hDe) (hr _ hDe)) (hl _ (ev_ne_zero_of_bihomogeneousRelationHypotheses D hD))

end G
end PadicSections

end
