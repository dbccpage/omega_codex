import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FirstHypotheses
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.FirstHypotheses.c_101_holds : ArtinGalois.Fam.FirstHypotheses.C_101 := by
  unfold ArtinGalois.Fam.FirstHypotheses.C_101
  intro hj h1 h2
  exact hj h1 h2

theorem ArtinGalois.Fam.FirstHypotheses.c_103_holds : ArtinGalois.Fam.FirstHypotheses.C_103 := by
  unfold ArtinGalois.Fam.FirstHypotheses.C_103
  intro hg h1 h2 ht h3 h4
  exact ⟨hg h1 h2, ht h3 h4⟩

theorem ArtinGalois.Fam.FirstHypotheses.c_13_holds : ArtinGalois.Fam.FirstHypotheses.C_13 := by
  unfold ArtinGalois.Fam.FirstHypotheses.C_13
  intro hj hG hL hS hT hd hD hW hO hP hone h61 h62 h63 hlim
  unfold ArtinGalois.Fam.FirstCompositionValuations.InductionStepOfAxisWeightMap
  intro h0
  unfold ArtinGalois.Fam.InductionStepImplication
  intro _ hUp hIns hCoefficientRingProperties hWeightRingProperties
  have hl := hlim hCoefficientRingProperties hWeightRingProperties
  have ho := hone h61 h62 h63
  exact hj h0 hG hL hS ho hl hT (hd hD hW hO hP hL ho hl h63) hUp hIns hCoefficientRingProperties hWeightRingProperties
