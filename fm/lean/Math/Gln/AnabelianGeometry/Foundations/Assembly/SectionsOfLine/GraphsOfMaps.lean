import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.Basic

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

structure GraphDichotomyHypotheses : Prop where
  a1 : GraphOfMapFirstReduction
  lf : DLf
  w1 : WeightTwoUnramifiedVanishing
  de : GraphOfMapSecondReduction
  dc : GraphOfMapThirdReduction
  op : DOpOf
  on : DOnOf
  st : DStOf
  en : GraphOfMapFourthReduction
  cu : GraphOfMapCuspReduction
  graphDichotomyForTriplesReduction₂ : GraphDichotomyForTriplesReduction
  graphDichotomyReduction₂ : GraphDichotomyReduction

theorem graphDichotomy_of_tripodMainTheorem (L : GraphDichotomyHypotheses) (hBr : Br) (hKc : KummerCharacterDataExists₂) (hTm : Tm) (hTa : CuspRamifiedFiniteCharacter) (hEa4 : DivisorsDetectExponents) (hEa5 : FiniteSetOfPlacesExists)
    (hCx : MoreConstantsStatement) (hDm : TripodMagnusFiltration) (hM1 : TripodTopologicalGroupLemma) (hEnd : EndAll) (hU : TripodMainTheorem) : GraphDichotomy := by
  have hA1 : CuspExponentStatement := L.a1 hBr hKc hTm hTa
  have hDe : DDe := L.de hKc hTm hEa4 hEa5 hA1
  have hDc : DDc := L.dc hBr hKc hTm hA1
  have hOp : DOp := L.op hBr hCx L.lf hDe hDc
  have hOn : DOn := L.on hBr hKc hTm hDm hA1
  have hSt : DSt := L.st hBr hCx hKc hTm hA1 L.lf
  have hEn : DEn := L.en hCx hKc hTm hEa4 hA1 L.lf hDe hDc hEnd
  have hCu : DCu := L.cu hBr hM1 hKc hTm hDm hA1 L.w1
  have h1 : GraphDichotomyForTriples := L.graphDichotomyForTriplesReduction₂ hCx L.lf hDe hDc hOp hOn hSt hEn hCu hEnd
  exact L.graphDichotomyReduction₂ hBr h1 hU

def GraphDichotomyOfHypotheses : Prop := GraphDichotomyHypotheses → Br → KummerCharacterDataExists₂ → Tm → CuspRamifiedFiniteCharacter → DivisorsDetectExponents → FiniteSetOfPlacesExists → MoreConstantsStatement → TripodMagnusFiltration → TripodTopologicalGroupLemma → EndAll → TripodMainTheorem → GraphDichotomy

theorem graphDichotomyOfHypotheses_holds : GraphDichotomyOfHypotheses := fun L => graphDichotomy_of_tripodMainTheorem L

end AffineCurveCorrespondences
end G
end PadicSections
