import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.BaseDataWithPowers
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.MapToPower
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.NonTorsionSum
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.FrameFromMap
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.PlacesSurjective
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.RestrictedAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.AutomorphismLift
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.AutomorphismRestriction
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.LevelJacobians

noncomputable section

open Classical

namespace PadicSections.G.Assembly₂

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

theorem frameExistence_of_subfield_of_model_statements (hSw : JacobianGaloisAuxiliaryE) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hKth : Kth) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hSw0 : JacobianGaloisAuxiliaryD)
    (hKtd : Ktd) (hKtb : Ktb) (hKtf : Ktf) (hneg : ThetaPullbackAlongNeg) (hZf : JacobianGaloisAuxiliaryF) (hPuE : ZarhinThetaJacobians.PuE)
    (hPuP : PuP) (hEx2 : CurveMapExistence) (hMp0 : FunctionFieldMapProperties) (hGv : GenericValuesStatement) (hTowerPairFirstStep : TowerPairFirstStep) (hTowerPairSecondStep : TowerPairSecondStep) (hMdE : MdE)
    (hJac : ThetaVarieties.Jac) (hLv0 : TowerLevelProperty) (hGE : NonHyperellipticDiagonalPair.GenEx) (hGU : NonHyperellipticDiagonalPair.HGenUp) (hGC : GenusBoundOfPicardInjection)
    (hPaP : PadicSections.G.BaseDataWithPowers.PaP) (hZKw : PadicSections.G.SubfieldStatements.ZKw) (hEqW : PadicSections.G.SubfieldStatements.EqW)
    (hGnP : PadicSections.G.ModelStatements.GnP) (hZmE : PadicSections.G.ModelStatements.ZmE) : FrE := by
  have hLf := PadicSections.G.AutomorphismLift.lf hEx2
  have hR1 := PadicSections.G.LevelJacobianStatements.r1_of hTowerPairFirstStep (PadicSections.G.LevelJacobians.mJ hMdE hJac hLv0 hTowerPairFirstStep hGE hGU hGC)
    (PadicSections.G.BaseAutomorphismAction.zKg hTowerPairSecondStep hZKw) (PadicSections.G.BaseAutomorphismAction.eqU hTowerPairSecondStep hLf hEqW)
  have hR2a := PadicSections.G.NonTorsionJacobianMap.mapToPower_exists_of_nonTorsionSum hSw hAu0 hDe hKth hInducedJacobianMapProperty hSw0 hKtd hKtb hKtf hneg PadicSections.G.ModelDegreeZeroDivisor.nonTorsionSum_holds
  have hR2b := PadicSections.G.FrameFromMap.frameFromMap_of_hypotheses hZf hPuE hPuP hEx2 hKth hKtb hMp0 hKtd hneg hGnP hZmE
    (PadicSections.G.AutomorphismRestriction.rs hMp0) hLf (PadicSections.G.PlacesSurjective.gpE hGv) (PadicSections.G.PlacesSurjective.unS hMp0)
  exact PadicSections.G.BaseDataWithPowers.frameExistence_of_baseDataWithPowers hPaP
    (PadicSections.G.HomomorphismIdentity.pr_of_r1_r2 hR1 (PadicSections.G.MapToPowerStatements.r2_of_parts hR2a hR2b))

end PadicSections.G.Assembly₂
