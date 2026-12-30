import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim

theorem finJoin_holds : ArtinAllFieldsProofs.Dim.FinJoin := by
  intro hCore hRes Γ _ D b0 hP A _ ρ hA
  refine hCore Γ D (fun H => HomologicalDimensionLEOnAcyclic H b0) hP A ρ b0 (fun H hH => ?_)
  exact hH A (ρ.comp H.subtype) (hRes Γ A ρ H hA)

end ArtinAllFieldsProofs.Dim
