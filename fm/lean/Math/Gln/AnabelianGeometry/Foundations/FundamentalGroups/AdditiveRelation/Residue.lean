import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.CommonResidue
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ResidueConstant

noncomputable section

namespace PadicSections
namespace G

theorem integralCongruentToConstant_holds : IntegralCongruentToConstant := by
  intro p _ W hW x hx
  rcases lt_or_eq_of_le ((W.valuation_le_one_iff x).2 hx) with h | h
  · refine ⟨0, ⟨1, le_rfl, by rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩, ?_⟩
    rwa [sub_zero]
  · exact unit_residue_eq_constant_holds p W hW x h

end G
end PadicSections
