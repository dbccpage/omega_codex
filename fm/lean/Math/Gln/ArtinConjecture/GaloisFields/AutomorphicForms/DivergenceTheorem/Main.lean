import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DivergenceTheorem.FundamentalDomainStokes
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.QuotientStokes
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
noncomputable section

theorem ArtinGalois.QuotientStokesForms.divergenceOfQuotient_holds : ArtinGalois.QuotientStokesForms.DivergenceOfQuotient := by
  unfold ArtinGalois.QuotientStokesForms.DivergenceOfQuotient ArtinGalois.QuotientStokesForms.QuotientStokesVanishing ArtinGalois.Z.ForallSetups
  intro _ _ _ K _ _ N X D n o β hD hsm heqv hlev hsupp hdec
  exact ArtinGaloisProofs.z6div.main X D o β hD hsm heqv hlev hsupp hdec
