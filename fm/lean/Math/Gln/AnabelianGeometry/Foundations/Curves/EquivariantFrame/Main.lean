import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.MainOfIsotypicPart
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.IsotypicPartNonzero
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.CartierInjectiveCoverStatement
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.CartierInjectiveCover
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.FixedElement
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.FixedElementExistence
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.CombinationNonconstant
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.PrimaryNonvanishing
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem levelFrameFirstProperty_of (hLv0 : TowerLevelProperty) (hAu0 : CurveAutomorphismProperties) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) (hKta : Kta) (hKtb : Ktb)
    (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) (hKth : Kth) (hneg : ThetaPullbackAlongNeg) (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement)
    (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hOp : AlgebraicBaseChangeAuxiliaryA) (hRamanujanPartCartierDecomposition : RamanujanPartCartierDecomposition) (hMdE : MdE) (hKd0 : CoverDifferentialsFirstProperty) (hKd1 : CoverDifferentialsSecondProperty) (hCa0 : CartierOperatorStatement)
    (hB1 : B1) (hEx2 : CurveMapExistence) (hMp0 : FunctionFieldMapProperties) (hBI : TateMapOnPicard) (hMX : MX) (hTowerPairFirstStep : TowerPairFirstStep) (hPuP : PuP) (hHw : FunctionFieldRiemannHurwitz) :
    LevelFrameFirstProperty :=
  levelFrameFirstProperty_of_ramanujanPartNonzero hLv0 hAu0 hInducedJacobianMapProperty hDe hKta hKtb hKtd hKtf hKth
    (ramanujanPartNonzero_of
      (ordinaryDifferentialExists_of hRamanujanPartCartierDecomposition (coverWithCartierInjective_of (unramifiedGaloisIsCover_of hEx2 hPv hGv hMp0 hDe hDe2) hMdE hDe hKd0 hKd1 hCa0 hLv0 hB1))
      (combinationComponentNonconstant_of hAu0 hDe hInducedJacobianMapProperty hPv hKth hKtd hKtf hKta hKtb hKtc hneg hLv0 hBI hMX hTowerPairFirstStep
        (ramanujanCombinationNonzeroOnPrimary_of hPuP hHw hLv0))
      (fixedElementOfNonconstant_of hGv hXt hJR hOp hAu0 hDe hInducedJacobianMapProperty hPv
        (fixedElementOfNonprincipal_of hAu0 hDe hDe2 hInducedJacobianMapProperty hPv hKth hKtd hKtf hKta hKtb hKtc hneg)))

end PadicSections.G.Mv
