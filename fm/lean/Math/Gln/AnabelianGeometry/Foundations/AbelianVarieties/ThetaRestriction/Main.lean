import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.SecondClause

namespace PadicSections.G.ThetaVarieties

theorem thetaRestriction_of (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) (hJhL : JhL) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L)
    (hJp : RationalSpanStatement) (hGn : PlaceDivisorTowerClause) (hAc : PlaceDivisorThirdStatement) (hPc : GaloisActionFirstClause) (hAv : PlaceDivisorSixthStatement) : J1v :=
  SecondClause.thetaRestriction_of_clauses hJh hLd hJhL hGv hPv hXt hJ8L hJp hGn hAc hPc hAv

end PadicSections.G.ThetaVarieties
