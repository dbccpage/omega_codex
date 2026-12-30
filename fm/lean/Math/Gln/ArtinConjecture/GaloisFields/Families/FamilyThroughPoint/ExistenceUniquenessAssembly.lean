import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
set_option autoImplicit false

theorem ArtinGalois.Fam.anchorFamilyWithNormalisationOfParts_holds : ArtinGalois.Fam.AnchorFamilyWithNormalisationOfParts := by
  intro ha hk B D c H C h0 hOK hG χ0 φ0 hA hS hO h1 h2
  obtain ⟨Z, hZ, hu⟩ := ha B D c H C h0 hOK hG χ0 φ0 hA hS hO h1 h2
  exact ⟨Z, hZ, hk B D c H C h0 hOK hG χ0 φ0 hA hS hO h1 h2 Z hZ, hu⟩
