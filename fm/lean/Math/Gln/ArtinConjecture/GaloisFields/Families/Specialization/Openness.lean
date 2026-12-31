import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false

theorem ArtinGalois.Fam.retractsAtLargeLevelsOfMatching_holds : ArtinGalois.Fam.RetractsAtLargeLevelsOfMatching := by
  unfold ArtinGalois.Fam.RetractsAtLargeLevelsOfMatching
  intro hM hR hO hA
  unfold ArtinGalois.Fam.RetractsAtAllLargeLevels
  intro B D c W0 C hN hS hC n j
  obtain ⟨πU, hπ, c1, h1⟩ := hM B D c W0 C hN hS hC n j
  obtain ⟨c2, h2⟩ := hO B D c W0 n j
  refine ⟨max (max c1 c2) 1, fun cc hcc k => ?_⟩
  exact hR B D c W0 C πU hπ hN hS n (ArtinGalois.Fam.aK D c n j k) cc (le_trans (le_max_right _ _) hcc) (hA B D c n j k)
    (h2 k cc (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc))
    (h1 cc (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc) k)
