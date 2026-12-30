import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.FiniteComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic

namespace DerivedPatching
theorem finP_of_topFin_geo_neat (h1 : ArithmeticGroupCohomology.TopFin) (h2 : ArithmeticGroupCohomology.GeometryPGL) (h3 : ArithmeticGroupCohomology.NeatLevelPGL) (h5 : ArithmeticGroupCohomology.CompTest) : ArithmeticGroupCohomology.PGLCohomologyFinite :=
  fun l F _ _ S T _ _ _ L a N _ _ j => FiniteDetectionOfClasses.fin_any h1 h2 h3 h5 B.auxiliary_places l F S T L a N j
end DerivedPatching
