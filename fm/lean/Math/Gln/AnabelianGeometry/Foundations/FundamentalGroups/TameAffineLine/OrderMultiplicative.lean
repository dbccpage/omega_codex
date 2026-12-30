import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

noncomputable section

namespace PadicSections
namespace G

open B V

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E] [Algebra K E]

theorem ord_algebraMap_unif_eq_ramificationIndex (hUE : ∀ W : HPlace k E, ∃ t, IsUnif W t)
    (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D) {W : HPlace k E} {V : HPlace k K}
    {e : ℕ} (hr : LiesOverWithRamificationIndex W V e) {t : K} (ht : IsUnif V t) :
    PlaceOrder₂ W (algebraMap K E t) = e := by
  obtain ⟨s, hs⟩ := hUE W
  have hv := hr.2 t s ht hs
  have ht0 : algebraMap K E t ≠ 0 := (map_ne_zero _).2 (ne_zero_of_isUnif₁₄ ht)
  have hv2 := valuation_eq_zpow_placeOrder₂ hUE hDE ht0 W hs
  rw [hv, ← zpow_natCast] at hv2
  exact (zpow_right_injective₀ (isUnif_valuation_pos₃ hs) (ne_of_lt hs.1) hv2).symm

theorem ord_algebraMap_eq_ramificationIndex_mul (hUK : ∀ V : HPlace k K, ∃ t, IsUnif V t)
    (hDK : ∀ f : K, f ≠ 0 → ∃ D : HDiv k K, IsDivOf k K f D)
    (hUE : ∀ W : HPlace k E, ∃ t, IsUnif W t)
    (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D) {W : HPlace k E} {V : HPlace k K}
    {e : ℕ} (hr : LiesOverWithRamificationIndex W V e) {u : K} (hu : u ≠ 0) :
    PlaceOrder₂ W (algebraMap K E u) = e * PlaceOrder₂ V u := by
  obtain ⟨t, ht⟩ := hUK V
  have ht0 : t ≠ 0 := ne_zero_of_isUnif₁₄ ht
  have hte := ord_algebraMap_unif_eq_ramificationIndex hUE hDE hr ht
  set m := PlaceOrder₂ V u
  set ε := u * t ^ (-m) with hε
  have hε0 : ε ≠ 0 := mul_ne_zero hu (zpow_ne_zero _ ht0)
  have hεo : PlaceOrder₂ V ε = 0 := by
    rw [hε, placeOrder_mul₂ hUK hDK hu (zpow_ne_zero _ ht0), placeOrder_zpow hUK hDK ht0, placeOrder_of_isUnif hUK hDK ht]
    ring
  have hεi0 : ε⁻¹ ≠ 0 := inv_ne_zero hε0
  have hεio : PlaceOrder₂ V ε⁻¹ = 0 := by
    rw [← zpow_neg_one, placeOrder_zpow hUK hDK hε0, hεo, mul_zero]
  have h1 : ε ∈ V.1 := (placeOrder_nonneg_iff_mem hUK hDK hε0 V).1 (le_of_eq hεo.symm)
  have h2 : ε⁻¹ ∈ V.1 := (placeOrder_nonneg_iff_mem hUK hDK hεi0 V).1 (le_of_eq hεio.symm)
  have hmap : ∀ x : K, x ∈ V.1 → algebraMap K E x ∈ W.1 := by
    intro x hx
    rw [← hr.1] at hx
    exact hx
  have hE0 : algebraMap K E ε ≠ 0 := (map_ne_zero _).2 hε0
  have hEo : PlaceOrder₂ W (algebraMap K E ε) = 0 :=
    placeOrder_eq_zero_of_mem_of_inv_mem hUE hDE hE0 W (hmap ε h1) (by rw [← map_inv₀]; exact hmap _ h2)
  have hu' : u = ε * t ^ m := by
    rw [hε, mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  have htE0 : algebraMap K E t ≠ 0 := (map_ne_zero _).2 ht0
  rw [hu', map_mul, map_zpow₀, placeOrder_mul₂ hUE hDE hE0 (zpow_ne_zero _ htE0), hEo,
    placeOrder_zpow hUE hDE htE0, hte]
  ring

end G
end PadicSections
