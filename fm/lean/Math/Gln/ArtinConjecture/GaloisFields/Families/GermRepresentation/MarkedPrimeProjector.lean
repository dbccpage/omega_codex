import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.ProjectorUpToConjugation
import Gln.ArtinConjecture.GaloisFields.Families.GermData.MarkedPlace
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open Filter ArtinGalois.JG
noncomputable section

theorem ArtinGaloisProofs.GermInertiaProjector.marks (U : At) : ArtinGaloisProofs.GermInertiaProjector.Marks U := by
  obtain ⟨idx, -, hidx⟩ := ArtinGaloisProofs.GermDataExistence.exists_idx U
  intro q
  have hov := ArtinGaloisProofs.GermDataExistence.isOver_marked_ofSeq_placeOver U q (hidx q)
  exact ⟨(U.M.fits.R _).2 ⟨idx q, hidx q⟩, hov, hov.isTau.1.2, hov.isFrob.1⟩

theorem ArtinGalois.InertiaProjectorUpToConjugation.marked_prime_projector_holds : ArtinGalois.InertiaProjectorUpToConjugation.JetProjectorUpToConjugation := by
  unfold ArtinGalois.InertiaProjectorUpToConjugation.JetProjectorUpToConjugation ArtinGalois.JG.Jets
  intro U V A _ _ _ _ π _ ρ hρ
  exact ArtinGaloisProofs.GermInertiaProjector.main U (ArtinGaloisProofs.GermInertiaProjector.marks U) V π ρ hρ
