import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue

namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.O PadicSections.V

section
variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem BOrdRegOutE_one (hUF : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hDF : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hUE : ∀ V : HPlace k E, ∃ t, IsUnif V t)
    (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    (W : HPlace k E) (hdeg : W.deg = 1) (V : HPlace k F)
    (hV : V.1 = W.1.comap (algebraMap F E)) {e : ℤ} (he : 0 < e)
    (hram : ∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F E a) = e * PlaceOrder₂ V a)
    {l : ℕ} (hl : 0 < l) (hlk : (l : k) ≠ 0) {f : F} {y : E} (hy : y ^ l = algebraMap F E f)
    (hf : f ≠ 0) (hgen : Algebra.adjoin F {y} = ⊤) (hdvd : (l : ℤ) ∣ PlaceOrder₂ V f) : e = 1 := by
  obtain ⟨t, ht⟩ := hUF V
  have ht0 : t ≠ 0 := ne_zero_of_isUnif₁₄ ht
  obtain ⟨m, hm⟩ := hdvd
  set h : F := t ^ m with hhdef
  have hh0 : h ≠ 0 := zpow_ne_zero _ ht0
  have hhl : h ^ l ≠ 0 := pow_ne_zero _ hh0
  set u : F := f / h ^ l with hudef
  have hu0 : u ≠ 0 := div_ne_zero hf hhl
  have hordu : PlaceOrder₂ V u = 0 := by
    have e1 : u * h ^ l = f := by rw [hudef]; field_simp
    have := placeOrder_mul₂ hUF hDF hu0 hhl V
    rw [e1, placeOrder_pow hUF hDF hh0, hhdef, placeOrder_zpow hUF hDF ht0, placeOrder_of_isUnif hUF hDF ht, hm] at this
    linarith
  have hvu : V.1.valuation u = 1 := by rw [valuation_eq_zpow_placeOrder₂ hUF hDF hu0 V ht, hordu, zpow_zero]
  have hu : W.1.valuation (algebraMap F E u) = 1 := by
    apply PadicSections.H.valuation_algebraMap_eq_one_of_comap₂ W.1
    rw [← hV]; exact hvu
  have hιh : algebraMap F E h ≠ 0 := (_root_.map_ne_zero _).2 hh0
  have hz : (y / algebraMap F E h) ^ l = algebraMap F E u := by
    rw [div_pow, hy, hudef, map_div₀, map_pow]
  have hgen' : ∀ x : E, ∃ q : F[X], x = aeval (y / algebraMap F E h) q := by
    intro x
    have hx : x ∈ Algebra.adjoin F {y} := by rw [hgen]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    refine ⟨p.comp (C h * X), ?_⟩
    rw [aeval_comp]
    have : aeval (y / algebraMap F E h) (C h * X) = y := by
      rw [map_mul, aeval_C, aeval_X]
      field_simp
    rw [this]
    exact hp.symm
  obtain ⟨s, hs⟩ := hUE W
  obtain ⟨α, hα⟩ := PadicSections.H.exists_base_valuation_eq_uniformizer W hdeg hDE hl hlk hz hu hgen' hs
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hα
    exact ne_zero_of_isUnif₁₄ hs ((Valuation.zero_iff _).1 hα.symm)
  have hια : algebraMap F E α ≠ 0 := (_root_.map_ne_zero _).2 hα0
  have hordα : PlaceOrder₂ W (algebraMap F E α) = 1 := by
    have e2 := valuation_eq_zpow_placeOrder₂ hUE hDE hια W hs
    rw [hα, ← zpow_one (W.1.valuation s)] at e2
    rw [zpow_one] at e2
    have e3 : W.1.valuation s ^ (1 : ℤ) = W.1.valuation s ^ PlaceOrder₂ W (algebraMap F E α) := by
      rw [zpow_one]; exact e2
    exact (zpow_right_injective₀ (isUnif_valuation_pos₃ hs) (ne_of_lt hs.1) e3).symm
  rw [hram α hα0] at hordα
  exact Int.eq_one_of_mul_eq_one_right he.le hordα

end
end G
end PadicSections
