import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.RieszHypotheses
import Gln.ArtinConjecture.GaloisFields.PadicGroups.Contragredient.IrreducibleUniqueness
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.dualUniq_holds : ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.DualUniq := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.DualUniq
  intro x N σ τ τ' h h'
  exact ArtinGaloisProofs.DualRepresentationUniqueness.irr_dual_uniq h h'
