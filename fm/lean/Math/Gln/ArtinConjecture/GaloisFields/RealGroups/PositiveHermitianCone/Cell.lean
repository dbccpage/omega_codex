import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.CellEuclidean
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.RCt

theorem cellG_holds : CellStatementGL := by
  intro E _ _ _ N hN
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have : Nonempty (AutomorphicRepresentationsGL.CP E) := ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
  exact ArtinGaloisProofs.t6_cell.posDefDetOneTuples_homeomorph_euclidean₂ (ι := AutomorphicRepresentationsGL.CP E) hN

end ArtinGalois.RCt
