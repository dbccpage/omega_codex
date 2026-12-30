import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Part01

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem specialGeneratorInSpanDescending_of_premises (hK3 : ThetaFactorRational) (hCa : CartierPreservesFunctions) (hP : PadicSections.G.PBasisExpansionStatement.P)
    (hUq : PadicSections.G.PBasisExpansionStatement.U) (hCv2 : TensorSubspaceThirdProperty) (hL2 : L2) (h0 : N0a) (hPp : MultiplicationByIntegerProperty) : SpecialGeneratorInSpanDescending :=
  specialGeneratorInSpanDescending_of_parts hP h0 (specialGeneratorInLevelSpan_of_pp_n0a hPp h0) spanElementSumOfPowers_holds (powerSumCoeffsDescend_of_pBasisExpansion hK3 hCa hP hUq hCv2 hL2 h0)

end PadicSections.G.Mv
