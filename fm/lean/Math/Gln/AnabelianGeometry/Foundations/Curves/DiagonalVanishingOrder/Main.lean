import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.PlacesAgreeExtension

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem diagonalValueTheta_glue (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS2 : S2) (hLD : PlaceDivisorFirstStatement) (hD0a : Mv.D0a)
    (hOne : RegularAtDiagonalCentresUniqueValue) (hLoc : RegularIsLocalQuotient) (hReg : DiagonalQuotientRegular) : Mv.D1a :=
  diagonalValue_glue
    (diagonalValueAtRationalPoint_of_quotientValue hReg (regular_unique_value_of_local_quotient hOne hLoc) (diagonalQuotientValue_of hPs hS0a))
    (diagonalValueAtNonrationalPoint_of_genericPoint (diagonal_value_generic_of_twist (genericCentreTwist_of hPs hS0a) (genericDiagonalPlacesAgree_of hPs hS0b hS0c hS2 hLD hD0a)))

end PadicSections.G
