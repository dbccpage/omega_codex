import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GeometryGluing
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Main02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.Main
import Gln.AnabelianGeometry.Foundations.GroupTheory.DivisibleTorsionGroups.Divisibility

namespace PadicSections
namespace G

theorem artinSchreierFamilyOddPrime_of_fixedPlaces (hTF : FrobeniusTraceFormula.TraceFormulaModPrimePower) (hFin : FiniteInertiaAtInftyCriterion) (hCnt : QuadraticFamilyCount)
    (hLin : QuadraticFamilyRankTwo) (hLim : DualTateModuleExists) (hGen : GenericArtinSchreierCurveExists)
    (hRed : PicTorsionGoodReduction) (hUnr : PicTorsionUnramifiedOffInfinity) (hOp : PicTorsionOpenStabilizer) (hFix : OddCharTwistedFrobeniusFixedPlaces) : ArtinSchreierFamilyOddPrime :=
  artinSchreierFamilyOddPrime_of_isotypicRep_of_descent
    (quadraticFamilyIsotypicRep_of_tate_count_rankTwo (quadraticFamilyTateModuleExists_of_torsionActions (jacobianTorsionActionsExist_of_unramified_of_open hTF torsionDivisibleOfCard_holds hGen hRed hUnr hOp hFix) hLim) hCnt hLin)
    character_sums_valuation hFin rankTwoRepLevelCoverDescent_holds

end G
end PadicSections
