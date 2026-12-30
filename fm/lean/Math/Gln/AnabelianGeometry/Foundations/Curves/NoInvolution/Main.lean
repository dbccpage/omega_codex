import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.InvolutionReduction
import Gln.AnabelianGeometry.Foundations.Curves.GenericPointPairs.ResidueFieldEquality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace NoInvolutionMain

theorem curveModelSecondProperty_of (hNI : NIc) (hBI : TateMapOnPicard) (hB2 : B2) (hB3 : B3') (hKta : Kta) (hKtb : Ktb)
    (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) (hKth : Kth) (hPh : TowerPairFirstStep) (hPhb : TowerPairSecondStep) (hPuP : PuP)
    (hEq1 : TowerPairAuxiliary) (hNHY : CurveModelFirstProperty) (hLv0 : TowerLevelProperty) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hGv : GenericValuesStatement) (hC0 : C0)
    (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) (hPc : GaloisActionFirstClause) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hCf : CurveWithFormSecondClause)
    (hExt : PadicSections.G.FieldMapExtensionStatement.Ext) (hAc : PlaceDivisorThirdStatement) (hDe2 : DerivationStatementTwo) : CurveModelSecondProperty :=
  InvolutionReduction.curveModelSecondProperty_of_involution hNI hBI hB2 hB3 hKta hKtb hKtc hKtd hKtf hKth hPh hPhb hPuP hEq1 hNHY
    hLv0 hAu0 hDe hGv
    (CurveInvolutionExistence.involutionOfConstantSum_of hGv hC0 hGn hPv hPc hXt hJR hAu0 hDe
      (CorrespondingPointField.invCore hCf hGn hGv hExt (ResidueFieldEquality.aEq hCf hGn hGv hAc hC0 hDe hDe2)))

end NoInvolutionMain

end PadicSections.G.Mv
