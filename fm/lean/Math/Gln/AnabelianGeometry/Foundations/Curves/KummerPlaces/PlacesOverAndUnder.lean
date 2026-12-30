import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

namespace PadicSections
namespace G
open B

section Val
variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem valuation_lt_one_iff_inv_not_mem₅ {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < A.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rw [one_lt_inv₀ h0]

theorem valuation_lt_one_iff_algebraMap {V : ValuationSubring F} {W : ValuationSubring M}
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) (c : F) :
    V.valuation c < 1 ↔ W.valuation (algebraMap F M c) < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap F M c ≠ 0 := (map_ne_zero _).2 hc
  rw [valuation_lt_one_iff_inv_not_mem₅ V hc, valuation_lt_one_iff_inv_not_mem₅ W hc', ← map_inv₀, hW]

theorem valuation_algebraMap_eq_zpow {V : ValuationSubring F} {W : ValuationSubring M}
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) {c t : F} (ht : t ≠ 0) {n : ℤ}
    (h : V.valuation c = V.valuation t ^ n) :
    W.valuation (algebraMap F M c) = W.valuation (algebraMap F M t) ^ n := by
  have hvt : V.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have hwt : W.valuation (algebraMap F M t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ht)
  have hx1 : V.valuation (c * t ^ (-n)) = 1 := by
    rw [map_mul, map_zpow₀, h, ← zpow_add₀ hvt, add_neg_cancel, zpow_zero]
  have hc : c ≠ 0 := by
    rintro rfl; simp at hx1
  have hxV : c * t ^ (-n) ∈ V := (ValuationSubring.valuation_le_one_iff _ _).1 hx1.le
  have hxV' : (c * t ^ (-n))⁻¹ ∈ V := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hx1, inv_one]
  have h1 := (hW _).2 hxV
  have h2 := (hW _).2 hxV'
  rw [← ValuationSubring.valuation_le_one_iff] at h1 h2
  rw [map_inv₀, map_inv₀] at h2
  have h3 : W.valuation (algebraMap F M (c * t ^ (-n))) = 1 := by
    refine le_antisymm h1 ?_
    have h0 : 0 < W.valuation (algebraMap F M (c * t ^ (-n))) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff, map_ne_zero]
      exact mul_ne_zero hc (zpow_ne_zero _ ht)
    exact (inv_le_one₀ h0).1 h2
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀] at h3
  calc W.valuation (algebraMap F M c)
      = W.valuation (algebraMap F M c) * W.valuation (algebraMap F M t) ^ (-n) *
          W.valuation (algebraMap F M t) ^ n := by
        rw [mul_assoc, ← zpow_add₀ hwt, neg_add_cancel, zpow_zero, mul_one]
    _ = _ := by rw [h3, one_mul]

theorem valuation_algebraMap_le_zpow {V : ValuationSubring F} {W : ValuationSubring M}
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) {c t : F} (ht : t ≠ 0) {n : ℤ}
    (h : V.valuation c ≤ V.valuation t ^ n) :
    W.valuation (algebraMap F M c) ≤ W.valuation (algebraMap F M t) ^ n := by
  have hvt : V.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have hwt : W.valuation (algebraMap F M t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ht)
  have hx : c * t ^ (-n) ∈ V := by
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_zpow₀]
    calc V.valuation c * V.valuation t ^ (-n) ≤ V.valuation t ^ n * V.valuation t ^ (-n) := by
          gcongr
      _ = 1 := by rw [← zpow_add₀ hvt, add_neg_cancel, zpow_zero]
  have hy := (hW _).2 hx
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_zpow₀, map_mul, map_zpow₀] at hy
  calc W.valuation (algebraMap F M c)
      = W.valuation (algebraMap F M c) * W.valuation (algebraMap F M t) ^ (-n) *
          W.valuation (algebraMap F M t) ^ n := by
        rw [mul_assoc, ← zpow_add₀ hwt, neg_add_cancel, zpow_zero, mul_one]
    _ ≤ 1 * W.valuation (algebraMap F M t) ^ n := by gcongr
    _ = _ := one_mul _

end Val

section Pl
variable {k F F₁ : Type} [Field k] [Field F] [Algebra k F] [Field F₁] [Algebra k F₁]
  [Algebra F F₁] [IsScalarTower k F F₁]

theorem exists_place_over₂ (V : HPlace k F) :
    ∃ W : HPlace k F₁, ∀ a : F, algebraMap F F₁ a ∈ W.1 ↔ a ∈ V.1 := by
  obtain ⟨W, hW⟩ := PadicSections.K.PlaceExtensionExistence.ext_exists (F := F) (K := F₁) V.1
  refine ⟨⟨W, fun c => ?_, ?_⟩, hW⟩
  · rw [IsScalarTower.algebraMap_apply k F F₁]
    exact (hW _).2 (V.2.1 c)
  · rintro rfl
    apply V.2.2
    rw [eq_top_iff]
    intro a _
    exact (hW a).1 trivial

theorem exists_place_under₂ {l : ℕ} (hl : l ≠ 0) (h : F) (y : F₁) (hy : y ^ l = algebraMap F F₁ h)
    (hgen : IntermediateField.adjoin F {y} = ⊤) (W : HPlace k F₁) :
    ∃ V : HPlace k F, ∀ a : F, algebraMap F F₁ a ∈ W.1 ↔ a ∈ V.1 := by
  have hyi : IsIntegral F y := by
    refine ⟨Polynomial.X ^ l - Polynomial.C h, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C h hl
    · simp [hy]
  refine ⟨⟨W.1.comap (algebraMap F F₁), fun c => ?_, ?_⟩, fun a => Iff.rfl⟩
  · show algebraMap F F₁ (algebraMap k F c) ∈ W.1
    rw [← IsScalarTower.algebraMap_apply k F F₁]
    exact W.2.1 c
  · intro htop
    have hF : ∀ c : F, algebraMap F F₁ c ∈ W.1 := by
      intro c
      have : c ∈ W.1.comap (algebraMap F F₁) := by rw [htop]; trivial
      exact this
    have hyW : y ∈ W.1 := by
      by_contra hyn
      have h1 : 1 < W.1.valuation y := by
        rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hyn
      have h2 : 1 < W.1.valuation (algebraMap F F₁ h) := by
        rw [← hy, map_pow]; exact one_lt_pow₀ h1 hl
      exact (not_le.2 h2) ((ValuationSubring.valuation_le_one_iff _ _).2 (hF h))
    apply W.2.2
    rw [eq_top_iff]
    intro a ha0
    clear ha0
    have ha : a ∈ Algebra.adjoin F ({y} : Set F₁) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyi.isAlgebraic, hgen]
      trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hyW
    | algebraMap c => exact hF c
    | add x z _ _ hx hz => exact W.1.add_mem _ _ hx hz
    | mul x z _ _ hx hz => exact W.1.mul_mem _ _ hx hz

end Pl

end G
end PadicSections
