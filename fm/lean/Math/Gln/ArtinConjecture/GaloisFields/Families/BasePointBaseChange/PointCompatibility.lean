import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.ComposedPoint
set_option autoImplicit false
noncomputable section

theorem ArtinGaloisProofs.FamilyBaseChangeExistence.basePointCompatible_holds : ArtinGaloisProofs.FamilyBaseChangeExistence.BasePointCompatible := by
  unfold ArtinGaloisProofs.FamilyBaseChangeExistence.BasePointCompatible
  intro _ B Δ D D' A A' L c φ φ' 𝔊 𝔊' 𝓕 𝓕' fi _ _ _ _ t₀ t ht₀ hts Z hZ hH x hx
  exact ArtinGaloisProofs.OldPointHeckePolynomials.main fi L 𝓕 𝓕' t₀ t ht₀ hts Z hZ hH x hx
