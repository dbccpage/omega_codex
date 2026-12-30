import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.GroupAction
import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.EtaleSummand
set_option autoImplicit false

theorem ArtinGalois.Fam.idempotentOfGaloisAction_holds : ArtinGalois.Fam.IdempotentOfGaloisAction := by
  unfold ArtinGalois.Fam.IdempotentOfGaloisAction
  intro hLG hP
  unfold ArtinGalois.Fam.ExistsIdempotentChainMap
  intro hL B D c H C hyp A _ σ r K _ ρ0 y hfrac hy hpat
  exact ArtinGaloisProofs.IdempotentChainMapExistence.main hLG hP hL hyp ρ0 y hfrac hy hpat
