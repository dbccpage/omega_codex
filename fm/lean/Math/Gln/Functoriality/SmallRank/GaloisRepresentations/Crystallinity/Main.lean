import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main
namespace Crystallinity
theorem spec : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of TwistedTraceFormula.spec
theorem crD : CrD := CrystallinityAssembly.crD spec
theorem crC : CrC := CrystallinityAssembly.crC spec
theorem crystallineEvenRankCM₂ : CrystallineEvenRankCM := CrystallinityAssembly.crystallineEvenRankCM_holds spec
theorem crW : CrW := CrystallinityAssembly.crW spec
theorem cr0 : AutomorphyLifting.CrystallineWeightZeroOddRank := CrystallinityAssembly.cr0 spec
theorem crystalline_twist_in_weight_range : CrystallineTwistInWeightRange := CrystallinityAssembly.crystalline_twist_in_weight_range spec
end Crystallinity
