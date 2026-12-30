import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.FixingElement
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.AntiInvarianceStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem curveModelSecondProperty_of_antiInvariance (hNI : NIc) (hBI : TateMapOnPicard) (hB2 : B2) (hB3 : B3') (hKta : Kta) (hKtb : Ktb)
    (hKtc : Ktc) (hKtf : Ktf) (hPh : TowerPairFirstStep) (hPhb : TowerPairSecondStep) (hPuP : PuP) (hEq1 : TowerPairAuxiliary) (hNHY : CurveModelFirstProperty)
    (hLv0 : TowerLevelProperty) (hAn : AntiInvariantClasses.KummerDivisorAntiInvariance) (hγ : AntiInvariantClasses.FNγ) : CurveModelSecondProperty :=
  KernelFixerAndInvolution.glue hNI
    (KernelFixerMembership.kernelElementFixingMem_of hBI hB3 hKta hKtb hKtc hKtf hPh hPhb hPuP hEq1 hNHY hLv0)
    (AntiInvariantAutomorphism.antiInvariantAutomorphismExists_of hBI hB2 hB3 hKta hKtb hKtc hKtf
      (AntiInvariantClasses.anti_invariant_automorphism_of_parts hB2 hKtc hKtf hAn hγ))

end PadicSections.G.Mv
