import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.BaseDataExistence
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.EquivarianceForSubfields
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.GenusCondition
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.SubfieldModel

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem frameExistence_of_hypotheses (hSw : JacobianGaloisAuxiliaryE) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hKth : Kth) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hSw0 : JacobianGaloisAuxiliaryD) (hKtd : Ktd)
    (hKtb : Ktb) (hKtf : Ktf) (hKta : Kta) (hKtc : Ktc) (hneg : ThetaPullbackAlongNeg) (hZf : JacobianGaloisAuxiliaryF)
    (hPuE : ZarhinThetaJacobians.PuE) (hPuP : PuP) (hEx2 : CurveMapExistence) (hMp0 : FunctionFieldMapProperties) (hGv : GenericValuesStatement) (hTowerPairFirstStep : TowerPairFirstStep) (hTowerPairSecondStep : TowerPairSecondStep)
    (hTowerPairFourthStep : TowerPairFourthStep) (hZKH : JacobianHomomorphismExistence) (hMdE : MdE) (hJac : ThetaVarieties.Jac) (hLv0 : TowerLevelProperty) (hGE : NonHyperellipticDiagonalPair.GenEx)
    (hGU : NonHyperellipticDiagonalPair.HGenUp) (hGC : GenusBoundOfPicardInjection) (hBI : TateMapOnPicard) (hGnB : GnB) (hB3 : B3') (hHm : ZarhinThetaJacobians.HomClosedUnderOperations)
    (hMx1 : ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (hTlE : ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing) (hRk : ZarhinThetaJacobians.HomFinitelyGeneratedIntegral) (hJG : ZarhinThetaJacobians.JacobianPointsPassToProducts) (hGx : ZarhinThetaJacobians.FunctionFieldBecomesCurve) (hUpJ : UpJ) (hBcK : BcK)
    (hAlgebraicBaseChangeProperty : AlgebraicBaseChangeProperty) (hPwE : PwE) (hGdn : Gdn) (hT8J : T8J) (hCzJ : CzJ) (hGcJ : ZarhinThetaJacobians.JacobianHasGeneratingPoints) : FrE :=
  PadicSections.G.Assembly₂.frameExistence_of_subfield_of_model_statements hSw hAu0 hDe hKth hInducedJacobianMapProperty hSw0 hKtd hKtb hKtf hneg hZf hPuE hPuP hEx2 hMp0
    hGv hTowerPairFirstStep hTowerPairSecondStep hMdE hJac hLv0 hGE hGU hGC
    (PadicSections.G.BaseDataExistence.paP hTowerPairFourthStep hGx hJac hUpJ hBcK hAlgebraicBaseChangeProperty hTlE hPwE hGdn hT8J hCzJ hGcJ hLv0 hGE hGU)
    (PadicSections.G.FinitelyGeneratedOfFinite.zKw hZKH hTowerPairFourthStep)
    (PadicSections.G.JacobianMapEquivariance.eqW hInducedJacobianMapProperty hHm hMx1 hTlE hRk hBI hJG (PadicSections.G.PlacesSurjective.gpE hGv))
    (PadicSections.G.GenusCondition.gnP hKta hKtb hKtc hKtf hB3 hPuE hPuP hEx2 hKth hMp0 hKtd hneg hGnB hLv0 hGE hGU hGC
      hBI (PadicSections.G.SubfieldModel.zmE hMp0))
    (PadicSections.G.SubfieldModel.zmE hMp0)

end PadicSections.G.Mv
