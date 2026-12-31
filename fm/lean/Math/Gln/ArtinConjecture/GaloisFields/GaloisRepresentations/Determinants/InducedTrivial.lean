import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.InducedTrivialExistence
set_option autoImplicit false
open NumberField

theorem ArtinGalois.InducedDeterminant.nDetOne_holds : ArtinGalois.InducedDeterminant.NDetOne := by
  unfold ArtinGalois.InducedDeterminant.NDetOne
  intro hM _ hE hP hArt
  unfold ArtinGalois.InducedDeterminant.DetOne
  intro a ε r hL F K _ _ _ _ _ m
  obtain ⟨φ1, h1, h2⟩ := ArtinGaloisProofs.TrivialFamilyDeterminant.main hM hE hP hArt hL (F := F) (K := K) m
  exact ⟨ArtinGaloisProofs.TrivialFamilyDeterminant.trivialFamily K m, φ1, rfl, fun _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, h1, h2⟩
