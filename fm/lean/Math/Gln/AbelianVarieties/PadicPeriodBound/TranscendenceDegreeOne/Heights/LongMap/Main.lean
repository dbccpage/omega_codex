import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.FromParts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.Patterns
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.Shears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.Twist
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.Contraction
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.BaseCase
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.EndCase

namespace TranscendenceDegreeOne.E.Ca
theorem map3Stmt (T : BasicLawsStatement) (U : MovesAndCarriersStatement) (R : PartsDef34) (M : CarrierOrthogonalityProperty) (O : CarrierOrthogonality) (J : JetProperty) (C : CarrierStatement) (S : IndexMapProposition) : IndexMapStatement :=
  map3Stmt_of T U R M O J C S long_map_patterns long_map_shears twist_proposition long_map_contraction longMap_baseCase long_map_end_case

end TranscendenceDegreeOne.E.Ca
