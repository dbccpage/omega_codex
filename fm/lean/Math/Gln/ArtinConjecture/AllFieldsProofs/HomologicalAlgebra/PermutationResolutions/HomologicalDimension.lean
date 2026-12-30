import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs

set_option autoImplicit false

theorem ArtinAllFieldsProofs.Dim.hDJoin_holds : ArtinAllFieldsProofs.Dim.HDJoin := by
  intro hC Γ _ D b0 hres A _ ρ
  exact hC Γ D (fun H => ArtinAllFieldsProofs.Dim.HomologicalDimensionLE H b0) hres A ρ b0 (fun H hH => hH A (ρ.comp H.subtype))
