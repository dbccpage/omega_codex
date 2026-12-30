import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.UnitaryBaseChange
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.ConductorsOfSums
def CondSumGe : Prop := ArtinGalois.Par.AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) {ι : Type} [Fintype ι] (d : ι → ℕ) (V : ∀ i, LocalCorrespondence.WD x (d i))
  (s : ι → ℂ) {n : ℕ} (U : LocalCorrespondence.WD x n), LocalCorrespondence.WD.IsSum V s U → ∀ i, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (V i) ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U
def MemberConductorOfSumBound : Prop := CondSumGe → ArtinGalois.TemperedBaseChangeBounds.MemberConductorOfTemperedSteps
end ArtinGalois.ConductorsOfSums
