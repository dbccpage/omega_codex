import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TemperedBaseChangeBounds
open ArtinGalois.BoundedStepLemmas
def LocalBoundOfTemperedSteps : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → BoundedImageNoMonodromy → StepBd → StepEx → TopSupp → ArtinGalois.RamifiedPlaceBounds.LocBdW
def ConductorBoundOfTemperedSteps : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → StepCond → StepEx → TopSupp → ArtinGalois.RamifiedPlaceBounds.RamifiedConductorPartBound
def MemberConductorOfTemperedSteps : Prop := ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces → ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne → StepCond → StepEx → TopSupp → ArtinGalois.RamifiedPlaceBounds.MemCondW
end ArtinGalois.TemperedBaseChangeBounds
