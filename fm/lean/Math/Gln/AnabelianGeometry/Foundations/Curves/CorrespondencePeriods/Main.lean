import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.Main
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PrescribedPoles
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PairingRank
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.LogarithmOfPowers

namespace PadicSections.G.LocalCurveModels

theorem torsionMapIsCorrespondence_of (hPT : Patching₃) (hBS : CorrespondenceStatementB) (hD2 : D2) (hN1 : N1) (hN2 : N2) (hN3 : N3)
    (hL3 : L3) (hC3 : C3) (hG3 : G3) (hG4 : G4) (hBd : Bd) (hO1 : O1) (hO3 : O3) (hO4 : O4)
    (hO5 : O5) (hO6 : O6) (hH1 : H1) : TorsionMapIsCorrespondence :=
  torsionMapIsCorrespondence_of_periodPairingRank (LtL_OPb_holds hPT hBS hD2 hN2) gapPartIndependentOfLift_holds
    (pairing_rank_of_hypotheses hC3 hG3 hG4 hBd hO1 hO4 hD2) (logVanishesOnLevelZeroTorsion_of hN1 hN3 hL3)
    hO1 hO3 hO4 hO5 hO6 hH1 hD2

end PadicSections.G.LocalCurveModels
