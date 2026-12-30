import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.TrivialForm
set_option autoImplicit false

theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.trivExists_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists
  intro _ π _
  obtain ⟨π₀, h, hK⟩ := ArtinAllFieldsProofs.Z.G.trivExists_holds π.K
  exact ⟨π₀, by unfold ArtinSoluble.Z.Form.G; rw [hK], h⟩
