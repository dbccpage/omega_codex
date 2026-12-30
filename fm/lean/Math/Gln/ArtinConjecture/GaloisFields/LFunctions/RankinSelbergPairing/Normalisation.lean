import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TransferShift
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InverseRootBound
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def NormalisationBoundsOfRankinSelberg : Prop := ArtinGalois.Pair.LuoRudnickSarnakExponentBound → ArtinGalois.Pair.Orth → ArtinGalois.Pair.Adj → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphicAnalyticInputs.Tree →
  MSd → BrN
def Bridge102J2 : Prop := BrT → BrS → PairingContinuationsAgree → NormalisationBoundsOfRankinSelberg → ArtinGalois.Pair.LuoRudnickSarnakExponentBound → ArtinGalois.Pair.Orth → ArtinGalois.Pair.Adj → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphicAnalyticInputs.Tree → MSd → Bridge102
end ArtinGalois.PW
