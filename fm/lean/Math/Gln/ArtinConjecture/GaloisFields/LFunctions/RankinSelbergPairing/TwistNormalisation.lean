import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.Normalisation
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def TwNorm : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F), ArtinGalois.Aut.Sph f.φ → ∃ (g : RamanujanSelberg.Form F) (t : ℝ),
  ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm g ∧ ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum f) (fun v m => ArtinGalois.Pair.cuspFormDatum g v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * Complex.I) * m))
def NormalisationBoundsOfTwist : Prop := TwNorm → NormalisationBoundsOfRankinSelberg
def Bridge102J3 : Prop := BrT → BrS → PairingContinuationsAgree → NormalisationBoundsOfTwist → TwNorm → ArtinGalois.Pair.LuoRudnickSarnakExponentBound → ArtinGalois.Pair.Orth → ArtinGalois.Pair.Adj → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound →
  ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphicAnalyticInputs.Tree → MSd → Bridge102
end ArtinGalois.PW
