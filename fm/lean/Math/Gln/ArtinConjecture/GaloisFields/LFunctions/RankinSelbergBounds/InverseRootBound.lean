import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart01
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers

def MSd : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k), ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f → ∀ w : RamanujanSelberg.Pl k,
  ∀ z ∈ roots f w, ‖z‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1))
def SatakeExponentBelowHalf : Prop := ∀ (K : Fld) [NumberField K] (f : RamanujanSelberg.Form K), ArtinGalois.Aut.Sph f.φ → ∃ θ : ℝ, θ < 1 / 2 ∧
  ∀ (w : RamanujanSelberg.Pl K) (a : Multiset ℂ), RamanujanSelberg.Sat w f.φ a → ∀ z ∈ a, ‖z‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ θ
def ContinuationOfExponentData : Prop := MSd → SatakeExponentBelowHalf → ContinuationAndSummability
def InverseRootBoundsOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → MSd ∧ SatakeExponentBelowHalf
def RankinSelbergAssemblyExponentData : Prop := RankStarCountOfInput → ContinuationOfExponentData → RankinSelbergGrowthBounds → MajorantBound → FirstPartOfContinuation → SecondPartOfContinuation → BrumleyBoundOfContinuation → ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual → MSd → SatakeExponentBelowHalf → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehBound → ArtinGalois.AutomorphicAnalyticInputs.Tree →
  ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.AutomorphicAnalyticInputs.HarcosThornerConvexityBound → ArtinGalois.AutomorphicAnalyticInputs.Br → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw →
  ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.PW.A4true
end ArtinGalois.PW
