import Mathlib

namespace PadicSections
namespace G

theorem valuation_sub_lt_one_of_residue_eq {T : Type} [Field T] (W : ValuationSubring T) (a b : W)
    (h : IsLocalRing.residue W a = IsLocalRing.residue W b) :
    W.valuation ((b : T) - a) < 1 := by
  have h0 : IsLocalRing.residue W (b - a) = 0 := by rw [map_sub, h, sub_self]
  have hm : b - a ∈ IsLocalRing.maximalIdeal W := (IsLocalRing.residue_eq_zero_iff _).1 h0
  have := (W.valuation_lt_one_iff (b - a)).1 hm
  simpa using this

end G
end PadicSections
