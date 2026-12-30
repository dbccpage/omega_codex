import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂

structure ExtensionDichotomyHypotheses : Prop where
  fl : HFl
  tu : MarkedExtensionOfTowerGoodReduction
  tr : HTrOf
  kq : MarkedExtensionOfInnerFormTower
  r8 : MarkedExtensionFirstReduction
  bs : MarkedExtensionOfTowerMapMatch
  g4 : HG4Of
  mq : MarkedExtensionOfTowerIso
  hat : MarkedExtensionSecondReduction
  innerOrCurveReduction : ExtensionInnerOrCurveReduction

theorem extension_inner_or_curve_of_hypotheses (L : ExtensionDichotomyHypotheses) (hRg : AuxiliaryStatementNine) (hT2 : CurveSolutionUniqueness.InnerFormTowerIsomorphism) (hD0 : FrattiniRigidityAnyCusps) (hM3 : TripodProfiniteGroupLemma) (hKc : AffineCurveCorrespondences.KummerCharacterDataExists₂)
    (hTm : Tm) (hW1 : WeightTwoUnramifiedVanishing) (hPk : TowerMapIsMatch) (hTq : AuxiliaryStatementOne) (hH : GraphDichotomyOnOpenSubgroup) (hIj3 : TripodFrobeniusFixesTwoPlaces) (hSp : AuxiliaryStatement₃)
    (hSec : TowerIsoOfFixedPlaces) (hB1 : PointAtOnePlaceIsPoint) : ExtensionInnerOrCurveOffFinite := by
  have hTu : HTu := L.tu hRg
  have hTr : HTr := L.tr hTu
  have hKq : HKq := L.kq hT2 hD0 hTu
  have hR8 : MarkedExtensionRigidity := L.r8 hM3 hKc hTm hW1
  have hBs : HBs := L.bs hPk hTu hR8
  have hG4 : TripodConstantOrPoint := L.g4 hTq hH hIj3 hRg hSp
  have hMq : HMq := L.mq hSec hD0
  have hAT : FirstTripodSectionsConstant := L.hat hM3 hKc hTm hW1 L.fl hKq hBs hG4
  exact L.innerOrCurveReduction L.fl hKq hR8 hBs hG4 hTr hMq hAT hB1

def ExtensionDichotomyOfHypotheses : Prop := ExtensionDichotomyHypotheses → AuxiliaryStatementNine → CurveSolutionUniqueness.InnerFormTowerIsomorphism → FrattiniRigidityAnyCusps → TripodProfiniteGroupLemma → AffineCurveCorrespondences.KummerCharacterDataExists₂ → Tm → WeightTwoUnramifiedVanishing → TowerMapIsMatch →
  AuxiliaryStatementOne → GraphDichotomyOnOpenSubgroup → TripodFrobeniusFixesTwoPlaces → AuxiliaryStatement₃ → TowerIsoOfFixedPlaces → PointAtOnePlaceIsPoint → ExtensionInnerOrCurveOffFinite

theorem extensionDichotomyOfHypotheses_holds : ExtensionDichotomyOfHypotheses := fun L => extension_inner_or_curve_of_hypotheses L

end PuncturedLineSections
end G
end PadicSections
