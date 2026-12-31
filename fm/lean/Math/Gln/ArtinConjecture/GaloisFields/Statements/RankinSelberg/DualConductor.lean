import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.FamilyConductorBound
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FamilyConductorBounds
def DualCond : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V V' : LocalCorrespondence.WD x n),
  V.IsDual V' → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V' = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V
def FixedFormConductorOfDual : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphicAnalyticInputs.CondEps → DualCond → FixCondF
def FamilyConductorBoundOfTempered : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.RamifiedPlaceBounds.RamifiedConductorPartBound → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆ → ArtinGalois.AutomorphicAnalyticInputs.Tree → CondWF
end ArtinGalois.FamilyConductorBounds
