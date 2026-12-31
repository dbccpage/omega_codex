import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.GenusBoundBelow
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace G

open B

theorem valuation_ringEquiv_lt_one {E : Type} [Field E] (W : ValuationSubring E) (σ : E ≃+* E)
    (H : ∀ a : E, σ a ∈ W ↔ a ∈ W) {z : E} (hz : W.valuation z < 1) : W.valuation (σ z) < 1 := by
  have hzW : z ∈ W := (W.valuation_le_one_iff z).1 hz.le
  have hsW : σ z ∈ W := (H z).2 hzW
  by_contra hc
  have h1 : W.valuation (σ z) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 hsW) (not_lt.1 hc)
  have hs0 : σ z ≠ 0 := by rintro h; rw [h, Valuation.map_zero] at h1; exact zero_ne_one h1
  have hz0 : z ≠ 0 := by rintro rfl; exact hs0 (map_zero σ)
  have hinv : (σ z)⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [← map_inv₀] at hinv
  have hzi : z⁻¹ ∈ W := (H _).1 hinv
  have := (W.valuation_le_one_iff _).2 hzi
  rw [map_inv₀] at this
  have hv0 : W.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  have : 1 < (W.valuation z)⁻¹ := one_lt_inv₀ (zero_lt_iff.2 hv0) |>.2 hz
  exact absurd this (not_lt.2 (by assumption))

theorem not_stabilizes_of_apply_eq_const_mul {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] (hE : IsFunField k E)
    {V : HPlace k F} {W : HPlace k E} (hW : FunctionFieldPlaceLiesOver W V) {t : F} (ht : IsUnif V t)
    {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) {l : ℕ} (hl : 0 < l) {m : ℤ}
    (hm : D V = l * m) {y : E} (hy : y ^ l = algebraMap F E f)
    (σ : E ≃ₐ[F] E) {c : k} (hc1 : c ≠ 1) (hσ : σ y = algebraMap k E c * y) :
    ¬ (∀ a : E, σ a ∈ W.1 ↔ a ∈ W.1) := by
  intro H
  set T : E := algebraMap F E t
  have hvt : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hvt (by simp)
  have hT0 : T ≠ 0 := (map_ne_zero _).2 ht0
  set u : E := y * T ^ (-m)
  have hf := valuation_algebraMap_eq_zpow_of_liesOver₂ hW ht (hD V t ht)
  have hul : W.1.valuation u ^ l = 1 := by
    rw [map_mul, mul_pow, map_zpow₀, ← map_pow, hy, hf, ← zpow_natCast, ← zpow_mul]
    change W.1.valuation T ^ D V * W.1.valuation T ^ (-m * l) = 1
    rw [← zpow_add₀ ((Valuation.ne_zero_iff _).2 hT0), hm,
      show (l : ℤ) * m + -m * l = 0 by ring, zpow_zero]
  have hu1 : W.1.valuation u = 1 := eq_one_of_pow_eq_one_valueGroup₃ hl.ne' hul
  have huW : u ∈ W.1 := (W.1.valuation_le_one_iff _).1 hu1.le
  obtain ⟨c0, hc0⟩ := PadicSections.V.CPDeg1_value hE W huW
  have hσu : σ u = algebraMap k E c * u := by
    simp only [u, map_mul, map_zpow₀, hσ, T, AlgEquiv.commutes]; ring
  have h2 := valuation_ringEquiv_lt_one W.1 σ.toRingEquiv H hc0
  have h3 : σ.toRingEquiv (u - algebraMap k E c0) - (u - algebraMap k E c0) =
      algebraMap k E (c - 1) * u := by
    show σ (u - algebraMap k E c0) - _ = _
    rw [map_sub, hσu, IsScalarTower.algebraMap_apply k F E c0, AlgEquiv.commutes, map_sub, map_one]
    rw [← IsScalarTower.algebraMap_apply]; ring
  have h4 : W.1.valuation (algebraMap k E (c - 1) * u) < 1 := by
    rw [← h3]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 hc0)
  rw [map_mul, PadicSections.V.CPDeg1_vconst W (sub_ne_zero.2 hc1), hu1, one_mul] at h4
  exact lt_irrefl _ h4

end G
end PadicSections
