import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.WhittakerWeightAtPlace
set_option autoImplicit false
open NumberField

theorem ArtinGalois.AutomorphicHeckeAnalysis.Mz.ramifiedPlacesOfEllipticParameter_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mz.RamifiedPlacesOfEllipticParameter := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mz.RamifiedPlacesOfEllipticParameter
  intro hEll hST hH k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨-, -, -, -, -, -, hSL, hSch, -, -, -, -, hT, -⟩ := hH
  refine ⟨0, fun κ _ Tw hN S hW i B hBS τ => ?_⟩
  obtain ⟨f, Φs, Φi, -, b, hb, rfl⟩ := hBS
  obtain ⟨fd, hP⟩ := ArtinGaloisProofs.WhittakerWeightAtPlace.testData_pure S hW i
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.wtP
  push_cast
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨h, E, o, hΦ, hbv, hd, hpin⟩ := hb v
  rw [dif_pos h]
  exact ArtinGaloisProofs.WhittakerWeightAtPlace.place hT hSL hST hSch S hN i _ _ fd hP τ v h E o hΦ (b v) hbv hd hpin
