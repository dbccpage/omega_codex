import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.AbelianHeightProperties
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.AbelianReduction

namespace MumfordTateTateForms.LG.LevelRing
theorem stk : Stk := ⟨AH.facts2, AH.projectiveImmersionSiegel_holds, fun g => ⟨_, AH.hasRed g⟩⟩
end MumfordTateTateForms.LG.LevelRing
