import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.KleinFourAction

set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data NumberField

theorem ArtinGalois.AutomorphyLiftingGlobalData.l_lam_holds : ArtinGalois.AutomorphyLiftingGlobalData.L_lam := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.L_lam ArtinGalois.BNodes.Lam ArtinGalois.BNodes.ForAllGlobalDataNine
  intro hA p _ d1 d2 d3 d4 d5 d6 d7 d8 d9
  unfold ArtinGalois.Data.LamExists
  intro c hc c' hc'
  have : FiniteDimensional ℚ d9.K := ArtinGaloisProofs.FixedInfinitePlace.fd_K d9
  have : NumberField d9.K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  obtain ⟨h1, h2, hF⟩ := ArtinGaloisProofs.FixedInfinitePlace.four d9 hc hc'
  exact hA p d9.K c c' _ _ (fun x => rfl) (fun x => rfl) hF
