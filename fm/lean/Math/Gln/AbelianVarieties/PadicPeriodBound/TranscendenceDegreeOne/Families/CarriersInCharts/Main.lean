import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.CarriersInChart
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.SplitPointsOnCover
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main

namespace TranscendenceDegreeOne.E
theorem De.omU : All De.OmU := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ =>
  ⟨c.I_mem, fun z j => ((c.Ω_gr z).2.choose_spec.2 j).elim fun _ h => .of_mul_eq_one _ h.1⟩
theorem deepStmt (t : BasicLawsStatement) (r : PartsDef34) (s : NodeLiftStatement) : DeepLevelStatement := deep_of De.omU jetProperty_holds t r s splitPointsStatement_holds
end TranscendenceDegreeOne.E
