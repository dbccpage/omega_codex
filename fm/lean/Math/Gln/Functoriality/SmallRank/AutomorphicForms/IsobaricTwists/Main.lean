import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.TwistedSums
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
namespace UnitaryTraceFormula
theorem twistAux₂ : CuspFormTwists₂ := fun E _ _ W =>
  ⟨fun N hN l a Pi ha hc hC => TwistInfinitesimalCharacter.twist_infChar_and_satake_conj CyclicBaseChange.Top.inn W hN l a Pi ha hc hC,
    fun a b μ l S lA lB lam A B hμ hS hA hB hl => TwistInfinitesimalCharacter.exists_twist_isobaric_sum CyclicBaseChange.Top.inn W a b μ l S lA lB lam A B hμ hS hA hB hl⟩
theorem mem (h : StrongMultiplicityOneSplit) : Mem := TwistInfinitesimalCharacter.mem_of CyclicBaseChange.Top.inn CyclicBaseChange.Top.pInf CyclicBaseChange.Top.exponentDictionary_holds h
end UnitaryTraceFormula
