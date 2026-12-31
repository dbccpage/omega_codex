import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Part08

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem thetaSpecialization_of (hGn : PlaceDivisorTowerClause) (hCr : PlaceDivisorNinthStatement) (hLd : PlaceDivisorFourthStatement) (hQb : Qb) (hJa : CurveWithFormFirstStatement) (hJh : PlaceDivisorSeventhStatement) (completionFactA : Cnn)
    (hPv : PlaceDivisorSecondStatement) (hAv : PlaceDivisorSixthStatement) : J7c :=
  thetaSpecialization_of_clauses THEJ7cPfM_key thetaReductionAllDivisors_holds laurentExpansion_Cf_holds hGn hCr hLd hQb hJa hJh completionFactA hPv hAv

end PadicSections.G.ThetaVarieties
