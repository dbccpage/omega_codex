import Gln.ArtinConjecture.GaloisFields.Statements.Germs.GermData
import Gln.ArtinConjecture.SolubleLayers.Main.GroundFieldFamily

set_option autoImplicit false

namespace ArtinGaloisProofs.GermRepresentationGroundField

theorem ground_self (F Ω : DworkFamily.St.Fld) : ArtinGalois.Data.Ground F Ω F :=
  ⟨0, fun _ => F, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

end ArtinGaloisProofs.GermRepresentationGroundField

theorem ArtinGalois.JG.impAt_G_holds : ArtinGalois.JG.ImpAt_G := by
  unfold ArtinGalois.JG.ImpAt_G
  intro B Δ c h hc
  obtain ⟨Gr, e⟩ := ArtinSoluble.Main.FamilyTheorems.exists_ground h hc (ArtinGaloisProofs.GermRepresentationGroundField.ground_self Δ.d9.F Δ.d10.Ω)
  refine ⟨Gr, e, ?_⟩
  rw [Gr.datumOf.2.1, e]
  rfl
