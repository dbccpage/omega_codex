import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Statement
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW

theorem compactGroupMomentBoundsOfClauses_holds : CompactGroupMomentBoundsOfClauses := by
  intro ha hb hc hd hp k k' L K _ _ _ _ hS T c
  obtain ⟨N1, h1⟩ := ha hp k k' L K hS T c
  obtain ⟨N2, h2⟩ := hb hp k k' L K hS T c
  obtain ⟨N3, h3⟩ := hc hp k k' L K hS T c
  obtain ⟨N4, h4⟩ := hd hp k k' L K hS T c
  refine ⟨max (max N1 N2) (max N3 N4), fun Tw n gc D hB hN hle => ?_⟩
  have e1 := h1 Tw n gc D hB hN (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle)
  have e2 := h2 Tw n gc D hB hN (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle)
  have e3 := h3 Tw n gc D hB hN (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle)
  have e4 := h4 Tw n gc D hB hN (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle)
  exact ⟨e1.1, e1.2, e2, e3, e4⟩

end ArtinGalois.PW
