import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.LocalClause
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.NonspecialPoints
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.EffectiveRationality

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem jacobianTwelfthClause_of_placeDivisorStatements (hJ8 : J8) (hJ8L : J8L) (hJR : CurveWithFormFifthStatement) (hJ5 : J5) (hPc : GaloisActionFirstClause) (hAc : PlaceDivisorThirdStatement) (hCr : PlaceDivisorNinthStatement)
    (hAv : PlaceDivisorSixthStatement) : JacobianTwelfthClause :=
  jacobianTwelfthClause_of_reductionTrivial (torsionKernelOfReductionTrivial_of_parts (existsNonspecialRationalPoints_of hAv) (torsionReductionClause_of hJ8 hJ8L) (torsionDifferenceLocalRigidity_of hCr hJ8))
    hJ8 hJ8L hJR (placeDivisorTwelfthStatement_of hJ5 hPc hAc) hJ5

end PadicSections.G.ThetaVarieties
