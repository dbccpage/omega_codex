import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DegreeOneExtension.ParameterTransport
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.TraceConjugation
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF

theorem ArtinGalois.CharacterRestrictionTraces.deg1_holds : ArtinGalois.CharacterRestrictionTraces.ParameterTransportDegreeOne := by
  unfold ArtinGalois.CharacterRestrictionTraces.ParameterTransportDegreeOne
  intro x y e hs hq n V'
  have hn : ∀ s w, nrm s (ArtinGaloisProofs.deg1.φ e hs hq w) = nrm s w := fun s w => by
    show (y.q : ℂ) ^ (deg (ArtinGaloisProofs.deg1.φ e hs hq w) * s) = (x.q : ℂ) ^ (deg w * s)
    rw [ArtinGaloisProofs.deg1.deg_φ, hq]
  refine ⟨ArtinGaloisProofs.deg1.tp (ArtinGaloisProofs.deg1.φ_cont e hs hq) hn V', rfl, fun w' w h => ?_,
    ArtinGaloisProofs.deg1.tp_smallF_of_surjective _ hn (ArtinGaloisProofs.deg1.φ_surj e hs hq)⟩
  rw [ArtinGaloisProofs.deg1.tp_rho_apply, ← ArtinGaloisProofs.deg1.φ_uniq e hs hq h]
