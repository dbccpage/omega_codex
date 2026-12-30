import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.PowerBasis
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue

namespace PadicSections
namespace G

open PadicSections.B Polynomial

variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]

theorem valuation_algebraMap_eq_zpow_of_liesOver {W : HPlace k F₁} {V : HPlace k F} (hO : PlaceLiesOver₂ W V) {t : F}
    (ht : IsUnif V t) {g : F} {n : ℤ} (hg : V.1.valuation g = V.1.valuation t ^ n) :
    W.1.valuation (algebraMap F F₁ g) = W.1.valuation (algebraMap F F₁ t) ^ n := by
  have ht0 : t ≠ 0 := PadicSections.H.uniformizer_ne_zero₇ ht
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hg
    exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) hg.symm
  have hu : V.1.valuation (g / t ^ n) = 1 := by
    rw [map_div₀, map_zpow₀, ← hg, div_self ((Valuation.ne_zero_iff _).2 hg0)]
  have hsplit : algebraMap F F₁ g = algebraMap F F₁ (g / t ^ n) * (algebraMap F F₁ t) ^ n := by
    rw [← map_zpow₀, ← map_mul, div_mul_cancel₀ _ (zpow_ne_zero _ ht0)]
  rw [hsplit, map_mul, valuation_algebraMap_eq_one_of_liesOver hO hu, one_mul, map_zpow₀]

theorem valuation_le_iff_of_liesOver {W : HPlace k F₁} {V : HPlace k F} (hO : PlaceLiesOver₂ W V) {a b : F} (hb : b ≠ 0) :
    V.1.valuation a ≤ V.1.valuation b ↔
      W.1.valuation (algebraMap F F₁ a) ≤ W.1.valuation (algebraMap F F₁ b) := by
  rw [PadicSections.H.valuation_le_iff_div_mem₆ _ hb, PadicSections.H.valuation_le_iff_div_mem₆ _ ((_root_.map_ne_zero _).2 hb),
    ← map_div₀, hO]

variable [IsScalarTower k F F₁]

theorem kummer_unramified_of_valuation_eq_one (hdiv₁ : ∀ x : F₁, x ≠ 0 → ∃ D : HDiv k F₁, IsDivOf k F₁ x D)
    {W : HPlace k F₁} (hdeg : W.deg = 1) {V : HPlace k F} (hO : PlaceLiesOver₂ W V)
    {l : ℕ} (hl : 0 < l) (hlk : (l : k) ≠ 0) {f : F} {y : F₁} (hy : y ^ l = algebraMap F F₁ f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) (hf : V.1.valuation f = 1)
    {t : F} {t₁ : F₁} (ht : IsUnif V t) (ht₁ : IsUnif W t₁) :
    W.1.valuation (algebraMap F F₁ t) = W.1.valuation t₁ := by
  have ht0 : t ≠ 0 := PadicSections.H.uniformizer_ne_zero₇ ht
  have hu := valuation_algebraMap_eq_one_of_liesOver hO hf
  have halg : IsAlgebraic F y := ⟨X ^ l - C f, X_pow_sub_C_ne_zero hl f, by simp [hy]⟩
  have hgen : ∀ x : F₁, ∃ q : F[X], x = aeval y q := by
    intro x
    have hx : x ∈ (IntermediateField.adjoin F {y}).toSubalgebra := by
      rw [IntermediateField.mem_toSubalgebra, hadj]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, hp.symm⟩
  obtain ⟨α, hα⟩ := PadicSections.H.exists_base_valuation_eq_uniformizer W hdeg hdiv₁ hl hlk hy hu hgen ht₁
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hα
    exact PadicSections.H.uniformizer_ne_zero₇ ht₁ ((Valuation.zero_iff _).1 hα.symm)
  have hαlt : V.1.valuation α < 1 := (valuation_lt_one_iff_of_liesOver hO hα0).2 (hα ▸ ht₁.1)
  apply le_antisymm
  · exact ht₁.2 _ ((valuation_lt_one_iff_of_liesOver hO ht0).1 ht.1)
  · rw [← hα]
    exact (valuation_le_iff_of_liesOver hO ht0).1 (ht.2 α hαlt)

end G
end PadicSections
