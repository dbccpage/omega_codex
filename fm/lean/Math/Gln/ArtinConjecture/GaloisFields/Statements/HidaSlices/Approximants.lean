import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ApproximantHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
set_option autoImplicit false
open ArtinGalois.Fam (CanP Up AutomorphicInputs)
namespace ArtinGalois.ZApU
def ApprExU : Prop := ∀ [CanP], Up → AutomorphicInputs → ArtinGalois.ZV.ApprExC
def ApproximantFormsOfInputs : Prop := ∀ [CanP], Up → AutomorphicInputs → ArtinGalois.ZV.ApproximantEulerConvergence
def HidaExtU : Prop := ∀ [CanP], Up → AutomorphicInputs → ArtinGalois.LevelBaseChangePoints.HidaExt
end ArtinGalois.ZApU
