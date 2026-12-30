import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.CurveReduction
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.AntiInvariance
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.CommutingAutomorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace InvolutionReduction

theorem curveModelSecondProperty_of_involution (hNI : NIc) (hBI : TateMapOnPicard) (hB2 : B2) (hB3 : B3') (hKta : Kta) (hKtb : Ktb)
    (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) (hKth : Kth) (hPh : TowerPairFirstStep) (hPhb : TowerPairSecondStep) (hPuP : PuP)
    (hEq1 : TowerPairAuxiliary) (hNHY : CurveModelFirstProperty) (hLv0 : TowerLevelProperty) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hGv : GenericValuesStatement)
    (hInv : CurveInvolutionConjugation.InvolutionOfConstantSum) : CurveModelSecondProperty :=
  curveModelSecondProperty_of_antiInvariance hNI hBI hB2 hB3 hKta hKtb hKtc hKtf hPh hPhb hPuP hEq1 hNHY hLv0
    (PushInverseAntiInvariance.kummerDivisorAntiInvariance_of hAu0 hDe hKth hKtd hKtf hKtb hKta hKtc) (CommutingAutomorphism.fnγ hGv hInv)

end InvolutionReduction

end PadicSections.G.Mv
