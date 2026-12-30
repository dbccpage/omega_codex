import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem isDivOf_unique_of_uniformizers (hU : ∀ V : HPlace k E, ∃ t : E, IsUnif V t) {f : E} {D₁ D₂ : HDiv k E}
    (h₁ : IsDivOf k E f D₁) (h₂ : IsDivOf k E f D₂) : D₁ = D₂ := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  exact eq_of_zpow_eq_of_lt_one (Voc_unif_ne_zero V ht) ht.1 ((h₁ V t ht).symm.trans (h₂ V t ht))

theorem isDivOf_algebraMap_zero (b : k) (hb : b ≠ 0) : IsDivOf k E (algebraMap k E b) 0 := by
  intro V t _
  rw [Finsupp.coe_zero, Pi.zero_apply, zpow_zero]
  have ha : algebraMap k E b ≠ 0 := (map_ne_zero _).2 hb
  let u : V.1ˣ := ⟨⟨algebraMap k E b, V.2.1 b⟩, ⟨algebraMap k E b⁻¹, V.2.1 b⁻¹⟩,
    Subtype.ext (by simp [map_inv₀, mul_inv_cancel₀ ha]),
    Subtype.ext (by simp [map_inv₀, inv_mul_cancel₀ ha])⟩
  exact V.1.valuation_unit u

theorem deg_eq_sum_of_place_deg_one (hd : ∀ V : HPlace k E, V.deg = 1) (X : HDiv k E) : X.deg = X.sum fun _ n => n := by
  unfold HDiv.deg
  exact Finsupp.sum_congr (fun V _ => by rw [hd V]; simp)

theorem coeff_le_deg_of_effective (hd : ∀ V : HPlace k E, V.deg = 1) {X : HDiv k E} (hX : 0 ≤ X) (V : HPlace k E) :
    X V ≤ X.deg := by
  rw [deg_eq_sum_of_place_deg_one hd]
  by_cases hV : V ∈ X.support
  · exact Finset.single_le_sum (f := fun W => X W) (fun W _ => hX W) hV
  · rw [Finsupp.notMem_support_iff.1 hV]
    exact Finset.sum_nonneg (fun W _ => hX W)

theorem deg_transport_eq_of_place_deg_one {k' E' : Type} [Field k'] [Field E'] [Algebra k' E']
    (hd : ∀ V : HPlace k E, V.deg = 1) (hd' : ∀ V : HPlace k' E', V.deg = 1)
    (β : HPlace k E ≃ HPlace k' E') (X : HDiv k E) : (divisorEquivOfPlaceEquiv β X).deg = X.deg := by
  rw [deg_eq_sum_of_place_deg_one hd, deg_eq_sum_of_place_deg_one hd']
  show (Finsupp.equivMapDomain β X).sum (fun _ n => n) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index (fun _ => rfl)
    (fun _ _ _ => rfl)]

end G
end PadicSections

end
