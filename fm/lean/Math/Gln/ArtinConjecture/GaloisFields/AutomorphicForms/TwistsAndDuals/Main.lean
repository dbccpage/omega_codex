import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.TwistedForm
set_option autoImplicit false

theorem ArtinGalois.ComparisonReductions.nCompTw_holds : ArtinGalois.ComparisonReductions.NCompTw := by
  unfold ArtinGalois.ComparisonReductions.NCompTw ArtinGalois.LocalConstantInductionReductions.NCompTw
  intro L2 _ L hB
  refine ⟨?_, ArtinGaloisProofs.CompatibilityUnderTwist.compOne_of L⟩
  intro a ε r hL F _ _ f g φ η hf hg
  exact ⟨fun hD hAE => ArtinGaloisProofs.CompatibilityUnderTwist.tw_dual L2 hB hL f g φ η hf hg hD hAE,
    fun χ c hχ hc hT hAE => ArtinGaloisProofs.CompatibilityUnderTwist.tw_tw L2 hB hL f g φ η hf hg χ c hχ hc hT hAE⟩
