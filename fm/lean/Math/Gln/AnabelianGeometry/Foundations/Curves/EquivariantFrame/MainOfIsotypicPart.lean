import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ActionPairExistence
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ThetaDivisorEquivariance
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.IsotypicReduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem levelFrameFirstProperty_of_ramanujanPartNonzero (hLv0 : TowerLevelProperty) (hAu0 : CurveAutomorphismProperties) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hDe : DerivationStatement) (hKta : Kta) (hKtb : Ktb)
    (hKtd : Ktd) (hKtf : Ktf) (hKth : Kth) (hEz : RamanujanPartNonzero) : LevelFrameFirstProperty :=
  have hS := actionPairPreservesSpan_of2 hAu0 (pullbackClassEquivariant_of hInducedJacobianMapProperty hAu0 hDe hKtb hKta hKth hKtd hKtf)
  levelFrameFirstProperty_of_actionPair (compatibleActionPairExists_of hLv0) hS (characterPowerHasEigenform_of hAu0 hS hEz)

end PadicSections.G.Mv
