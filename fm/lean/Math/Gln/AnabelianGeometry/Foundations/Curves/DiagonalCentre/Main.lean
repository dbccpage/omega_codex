import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.KummerPairing

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem diagonal_centre_of_leading_terms_of_approximation (hPs : ThetaFunctionFourthStatement) (hS0b : S0b) (hS0c : S0c) (hS2 : S2) (hDv : Dv) (hRc2 : CurvePairSecondProperty)
    (hE : LeadingTermsBaseField) (hA : ApproximationByBaseField) : Mv.D0a :=
  diagonalCentre_glue
    (genericDiagonalCentreExists_of_twistedDiagonalCentre specializationBetweenGenericPoints_holds (compositeKeepsClassModLattice_of_ps hPs)
      (diagonalCentreClassDifference_of_rationalPoint hPs (classDifferenceAtRationalPoint_of_kummerPairing (torsionPairingDoubleOrthogonal_of_s2_dv hS2 hDv) (kummerPairingTrivialOnDifference_of_s0b_s0c_s2_rc2 hS0b hS0c hS2 hRc2)))
      (twistedDiagonalCentre_of_galoisMovesByTorsionPoint (reductionAtTwistedSpecialization_of hPs) galoisMovesByTorsionPoint_holds))
    (diagonalCentreSpecializes_of_compositeKeepsClass (compositeKeepsClassModLattice_of_ps hPs))
    (leadingTermsAtDiagonalPlace_of_baseField hE hA)

end PadicSections.G
