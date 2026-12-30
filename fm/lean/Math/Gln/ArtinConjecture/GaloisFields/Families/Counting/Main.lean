import Gln.ArtinConjecture.GaloisFields.Families.Counting.OperatorsCount
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountFiniteOrderCharacters
set_option autoImplicit false
open scoped Classical
noncomputable section

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.countInN5_holds : ArtinGalois.Fam.CountInN5 := by
  unfold ArtinGalois.Fam.CountInN5
  intro hPM hC B D c W0 hN hS n χ f φ h1 h2 h3 h4 h5 h6 πU hπ
  obtain ⟨c1, hc1⟩ := hC B D c W0 hN hS n χ f φ h1 h2 h3 h4 h5 h6 πU hπ
  obtain ⟨c2, hc2⟩ := hPM B D c W0 n χ f h1 h6.1
  refine ⟨max c1 c2, fun cc hcc => ?_⟩
  obtain ⟨o⟩ := ArtinGaloisProofs.CommutingOperatorsNebentypus.exOps W0 f cc πU hπ (hc2 cc (le_of_max_le_right hcc))
  exact ⟨o, hc1 cc (le_of_max_le_left hcc) o⟩
