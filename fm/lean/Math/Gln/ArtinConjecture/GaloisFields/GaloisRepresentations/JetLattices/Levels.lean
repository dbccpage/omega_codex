import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.LiftFromResidue
set_option autoImplicit false
open ArtinGalois.JetResidueLattice

theorem ArtinGalois.JetResidueLattice.levels_holds : ArtinGalois.JetResidueLattice.Levels := by
  unfold ArtinGalois.JetResidueLattice.Levels
  intro U hFU A₀ r ρ₀ hrep hread hres
  exact ArtinGaloisProofs.ContinuousLimitLiftTransfer.main U hFU A₀ r ρ₀ hrep hread hres
