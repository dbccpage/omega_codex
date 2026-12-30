import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.IntegralCohomologyLattice
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyLattice.FinitelyGenerated
set_option autoImplicit false
noncomputable section
open ArtinGalois ArtinGalois.Fam

theorem ArtinGalois.Fam.Intg.latFin_holds : ArtinGalois.Fam.Intg.LatFin := by
  unfold ArtinGalois.Fam.Intg.LatFin
  intro B D W0 U Uw S hL hU
  obtain ⟨hO, hC, hT⟩ := ArtinGaloisProofs.CohomologyLatticeFinite.lev_good hL
  exact ArtinGaloisProofs.CohomologyLatticeFinite.cohomologyLattice_fg_and_span_eq_top W0 U hO hC hT hU D.β
