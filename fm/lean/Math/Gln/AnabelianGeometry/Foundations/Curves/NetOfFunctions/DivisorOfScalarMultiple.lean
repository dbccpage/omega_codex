import Gln.AnabelianGeometry.Foundations.Curves.Nets.TangentMembers

namespace PadicSections
namespace G

open PadicSections.B

theorem place_valuation_algebraMap_eq_one₁₈ {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F) {c : k}
    (hc : c ≠ 0) : V.1.valuation (algebraMap k F c) = 1 := by
  have hne : algebraMap k F c ≠ 0 := (map_ne_zero _).2 hc
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < V.1.valuation (algebraMap k F c) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem divisorConstMul_holds (k F : Type) [Field k] [Field F] [Algebra k F] : DivisorConstMul k F := by
  intro f c D hc
  constructor
  · intro h V t ht
    have := h V t ht
    rwa [map_mul, place_valuation_algebraMap_eq_one₁₈ V hc, one_mul] at this
  · intro h V t ht
    rw [map_mul, place_valuation_algebraMap_eq_one₁₈ V hc, one_mul]
    exact h V t ht

end G
end PadicSections
