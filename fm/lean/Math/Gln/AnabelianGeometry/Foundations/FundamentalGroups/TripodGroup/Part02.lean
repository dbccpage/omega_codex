import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.CompactGroupStatements

noncomputable section

namespace PadicSections
namespace G

open NrLE

theorem fin0Up_of (hP : DeviationFiltrationRigid) : CocycleTrivial := by
  intro D _ _ _ _ _ I x hx hS hT H _ al hc c hco N hN hcN h0 h0N q hq g
  have c1 : c 1 = 1 := by
    have e := hco 1 1
    simp only [mul_one, map_one, MulAut.one_apply] at e
    exact (mul_eq_left.mp e.symm)
  have ek : c (g * h0 * g⁻¹) = 1 := hcN _ (hN.conj_mem h0 h0N g)
  have eg : c g * al g (c g⁻¹) = 1 := by
    rw [← hco, mul_inv_cancel, c1]
  have e2 : c (g * h0 * g⁻¹) = c g * al g (al h0 (c g⁻¹)) := by
    rw [hco, hco, hcN h0 h0N, map_one, mul_one, map_mul, MulAut.mul_apply]
  have e3 : al h0 (c g⁻¹) = c g⁻¹ := by
    have : al g (al h0 (c g⁻¹)) = al g (c g⁻¹) := by
      apply mul_left_cancel (a := c g)
      rw [← e2, ek, eg]
    exact (al g).injective this
  have y1 : c g⁻¹ = 1 := (hP D I x hx hT H al hc h0 q hq).2 hS _ e3
  rw [y1, map_one, mul_one] at eg
  exact eg

end G
end PadicSections
