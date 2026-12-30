import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.FiniteExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.ResidueFieldDescent

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_valuationSubring_comap_eq₁₀ {F M : Type} [Field F] [Field M] (f : F →+* M) (v : ValuationSubring F) :
    ∃ W : ValuationSubring M, W.comap f = v := by
  obtain ⟨W, hW1, hW2⟩ := (LocalSubring.map f v.toLocalSubring).exists_le_valuationSubring
  refine ⟨W, le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra hxv
    have hxi : x⁻¹ ∈ v := (v.mem_or_inv_mem x).resolve_left hxv
    have hx0 : x ≠ 0 := by rintro rfl; exact hxv v.zero_mem
    have hmem : f x⁻¹ ∈ (LocalSubring.map f v.toLocalSubring).toSubring := ⟨x⁻¹, hxi, rfl⟩
    have hu : IsUnit (Subring.inclusion hW1 ⟨f x⁻¹, hmem⟩) := by
      refine IsUnit.of_mul_eq_one (⟨f x, hx⟩ : W.toSubring) ?_
      apply Subtype.ext
      show f x⁻¹ * f x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hu' := hW2.map_nonunit _ hu
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu'
    obtain ⟨y, hy, hyb⟩ := b.2
    have h1 : f (x⁻¹ * y) = 1 := by
      rw [map_mul, hyb]
      exact congrArg Subtype.val hb
    have h2 : x⁻¹ * y = 1 := f.injective (h1.trans (map_one f).symm)
    have hyx : x = y := (inv_mul_eq_one₀ hx0).1 h2
    exact hxv (hyx ▸ hy)
  · intro x hx
    exact hW1 ⟨x, hx, rfl⟩

theorem valuation_eq_zpow_of_comap_valuation_eq_zpow {F F' : Type} [Field F] [Field F'] (φ : F →+* F')
    (W : ValuationSubring F') (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℤ)
    (h : (W.comap φ).valuation a = (W.comap φ).valuation b ^ n) :
    W.valuation (φ a) = W.valuation (φ b) ^ n := by
  have hbn : b ^ n ≠ 0 := zpow_ne_zero n hb
  have hvb : (W.comap φ).valuation b ^ n ≠ 0 := zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb)
  have h1 : (W.comap φ).valuation (a * (b ^ n)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, h, mul_inv_cancel₀ hvb]
  have h2 := (Hzk.comap_valuation_eq_one_iff₃ φ W _ (mul_ne_zero ha (inv_ne_zero hbn))).1 h1
  have hφb : φ b ≠ 0 := (map_ne_zero φ).2 hb
  have hwb : W.valuation (φ b) ^ n ≠ 0 := zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hφb)
  rw [map_mul, map_inv₀, map_zpow₀, map_mul, map_inv₀, map_zpow₀] at h2
  exact (mul_inv_eq_one₀ hwb).1 h2

theorem unramifiedKummerDivisorDivisible_holds : UnramifiedKummerDivisorDivisible := by
  intro k F F' _ _ _ _ _ _ _ l hk hl hF hfd y f hy hunr
  classical
  haveI := hk
  have hF' : IsFunField k F' := PadicSections.V.isFunField_of_finiteDimensional₇ hF
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k F hF).2.2.1 (f : F) f.ne_zero
  refine ⟨D, hD, fun V => ?_⟩
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hF).2.1 V
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₁₀ (algebraMap F F') V.1
  have hWk : ∀ c : k, algebraMap k F' c ∈ W := fun c => by
    rw [IsScalarTower.algebraMap_apply k F F', ← ValuationSubring.mem_comap, hW]
    exact V.2.1 c
  have hWtop : W ≠ ⊤ := by
    intro h
    apply V.2.2
    rw [← hW, h]
    ext x
    simp
  let V' : HPlace k F' := ⟨W, hWk, hWtop⟩
  have ht' := hunr V V' hW t ht
  have hf0 : (f : F) ≠ 0 := f.ne_zero
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hl.ne_zero] at hy
    exact hf0 ((map_eq_zero_iff _ (algebraMap F F').injective).1 hy.symm)
  obtain ⟨D', hD'⟩ := (PadicSections.V.CBaseT_base k F' hF').2.2.1 y hy0
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  have e1 := hD V t ht
  rw [← hW] at e1
  have e3 := valuation_eq_zpow_of_comap_valuation_eq_zpow (algebraMap F F') W _ _ hf0 ht0 (D V) e1
  have e2 : W.valuation y = W.valuation (algebraMap F F' t) ^ D' V' := hD' V' _ ht'
  have e4 : W.valuation (algebraMap F F' (f : F)) =
      W.valuation (algebraMap F F' t) ^ ((l : ℤ) * D' V') := by
    rw [← hy, map_pow, e2, ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [e3] at e4
  have hlt : W.valuation (algebraMap F F' t) < 1 := ht'.1
  have hpos : 0 < W.valuation (algebraMap F F' t) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ht0))
  have := (zpow_right_strictAnti₀ hpos hlt).injective e4
  exact ⟨D' V', this⟩

end G
end PadicSections
