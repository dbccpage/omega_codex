import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.HomotopyArgument
import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.FineMesh
import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.WeakApproximation
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument

theorem subCore_of (hF4 : UniformLengthRatioContinuity) (hH4 : HullSmall4) : ArtinGalois.FactorFourRefinement.SubCore := by
  unfold ArtinGalois.FactorFourRefinement.SubCore
  intro K _ _ N X c hS _ e R B hR hB hb
  exact core X hF4 hH4 c hS _ _ e R B hR hB hb

end ArtinGaloisProofs.SubdivisionArgument

theorem ArtinGalois.FactorFourRefinement.subCore_holds : ArtinGalois.FactorFourRefinement.SubCore :=
  ArtinGaloisProofs.SubdivisionArgument.subCore_of ArtinGaloisProofs.SubdivisionArgument.uniformLengthRatioContinuity_holds ArtinGaloisProofs.SubdivisionArgument.hullSmall4_holds
