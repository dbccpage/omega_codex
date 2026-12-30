import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.RieszHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.WhittakerUniqueness
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence

theorem locIso_holds : ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.LocIso := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.LocIso
  intro k _ _ Tw n i τ w φ φ' σ σ' hm hm' hl hl'
  exact ArtinGaloisProofs.WhittakerKirillovProducts.loc_same (Nat.succ_pos _) (ArtinGaloisProofs.WhittakerKirillovProducts.mem_sat hm hm') hl hl'

end ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence
