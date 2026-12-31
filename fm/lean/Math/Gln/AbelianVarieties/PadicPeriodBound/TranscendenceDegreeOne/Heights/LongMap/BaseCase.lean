import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.BaseCaseSmallerModulus
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.Patterns

namespace TranscendenceDegreeOne.E.Ca
theorem longMap_baseCase : LongMapBaseCase := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ δ _ _ _ _ _ _ _ _ _ _ _ z J d _ pk zc H =>
  TwoLevelData.IsPatternTable.bas (t := BJ.kx H.s.e) ⟨fun x x' j => (BJ.pattern_apply_at _).trans (by simp only [BJ.nm, BJ.kb, cond, add_zero, ← two_mul δ]),
    fun _ _ o => ⟨BJ.cov_pattern zero_le_one o, H.jk z d zero_le_one o⟩, fun _ => H.val z J, fun _ y u => (H.matrixAction_over z J u.1).2 y⟩ d z pk zc

end TranscendenceDegreeOne.E.Ca
