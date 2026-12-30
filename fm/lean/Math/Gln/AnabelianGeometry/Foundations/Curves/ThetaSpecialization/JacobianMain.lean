import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.LinearCombinationMap

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem jacobianThetaSpecialization_of (hGn : PlaceDivisorTowerClause) (hCr : PlaceDivisorNinthStatement) (hLd : PlaceDivisorFourthStatement) (hQb : Qb) (hJa : CurveWithFormFirstStatement) (hJh : PlaceDivisorSeventhStatement) (completionFactA : Cnn)
    (hPv : PlaceDivisorSecondStatement) (hAv : PlaceDivisorSixthStatement) : J7b :=
  jacobianThetaSpecialization_of_thetaSpecialization (thetaSpecialization_of hGn hCr hLd hQb hJa hJh completionFactA hPv hAv) hGn hPv

end PadicSections.G.ThetaVarieties
