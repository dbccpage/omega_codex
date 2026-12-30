import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeResidue
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.ConjugationDescent
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Newton

theorem ArtinGalois.JetResidueLattice.residueDown_holds : ArtinGalois.JetResidueLattice.ResidueDown := by
  unfold ArtinGalois.JetResidueLattice.ResidueDown ArtinGalois.JG.Jets
  intro U V _ A _ _ _ hJ π _ ρ _ hC
  haveI := U.S.fd
  exact ArtinGaloisProofs.NoetherDeuringDescent.down U.S.E hJ.res (EventuallyGaloisSequences (ArtinGalois.Lift.kF U.S.δ U.S.F) : Set (ℕ → G)) U.r₀ ρ hC
