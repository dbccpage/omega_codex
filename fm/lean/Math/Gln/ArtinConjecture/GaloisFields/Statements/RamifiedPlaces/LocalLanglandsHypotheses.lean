import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalProperties
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TopFieldLocalInputs
def TopFieldT : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → LocalCorrespondence.LLC → ArtinGalois.TopFieldSupport.TopField
def LocConsR2 : Prop := LocalCorrespondence.LLC → ArtinGalois.DeepLocalFacts.LocConsR
def StepCondC : Prop := ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.BoundedStepLemmas.StepCond
end ArtinGalois.TopFieldLocalInputs
