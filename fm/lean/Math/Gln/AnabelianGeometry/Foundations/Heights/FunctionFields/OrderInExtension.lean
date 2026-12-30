import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

namespace PadicSections
namespace G
namespace PlaceOrderUnderExtension

open B V Sa

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem order_at_place_eq_ord (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {x : F} (hx : x ≠ 0)
    (V : HPlace k F) : placeOrder₅ k V x = PlaceOrder₂ V x := by
  classical
  have h : x ≠ 0 ∧ ∃ D, IsDivOf k F x D := ⟨hx, hD x hx⟩
  unfold placeOrder₅
  rw [dif_pos h]
  exact (placeOrder_eq_of_isDivOf hU h.2.choose_spec V).symm

end

section
variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]

theorem unit_map {W : HPlace k E} {V : HPlace k F} (hWV : W.1.comap (algebraMap F E) = V.1)
    {u : F} (h1 : u ∈ V.1) : algebraMap F E u ∈ W.1 := by
  rw [← hWV] at h1; exact h1

theorem ord_map (hUF : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hDF : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hUE : ∀ W : HPlace k E, ∃ t, IsUnif W t)
    (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    {W : HPlace k E} {V : HPlace k F} (hWV : W.1.comap (algebraMap F E) = V.1)
    {t : F} (ht : IsUnif V t) {g : F} (hg : g ≠ 0) :
    PlaceOrder₂ W (algebraMap F E g) = PlaceOrder₂ V g * PlaceOrder₂ W (algebraMap F E t) := by
  have ht0 : t ≠ 0 := ne_zero_of_isUnif₁₄ ht
  set n := PlaceOrder₂ V g with hn
  have htn : t ^ n ≠ 0 := zpow_ne_zero _ ht0
  set u : F := g / t ^ n with hu
  have hu0 : u ≠ 0 := div_ne_zero hg htn
  have hvu : V.1.valuation u = 1 := by
    rw [hu, map_div₀, map_zpow₀, valuation_eq_zpow_placeOrder₂ hUF hDF hg V ht, ← hn]
    exact div_self (zpow_ne_zero _ (Voc_unif_ne_zero V ht))
  have hu1 : u ∈ V.1 := (V.1.valuation_le_one_iff u).1 (le_of_eq hvu)
  have hu2 : u⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hvu, inv_one])
  have hgu : g = u * t ^ n := by rw [hu]; field_simp
  have hmu : algebraMap F E u ≠ 0 := (map_ne_zero _).2 hu0
  have hmt : algebraMap F E t ≠ 0 := (map_ne_zero _).2 ht0
  have hmtn : (algebraMap F E t) ^ n ≠ 0 := zpow_ne_zero _ hmt
  rw [hgu, map_mul, map_zpow₀, placeOrder_mul₂ hUE hDE hmu hmtn, placeOrder_zpow hUE hDE hmt,
    placeOrder_eq_zero_of_mem_of_inv_mem hUE hDE hmu W (unit_map hWV hu1) (by rw [← map_inv₀]; exact unit_map hWV hu2), zero_add]

end

end PlaceOrderUnderExtension
end G
end PadicSections
