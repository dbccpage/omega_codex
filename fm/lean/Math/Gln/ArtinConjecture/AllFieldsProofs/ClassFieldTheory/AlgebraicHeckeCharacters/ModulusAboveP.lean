import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelAbove
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open NumberField IsDedekindDomain

open ArtinSoluble ArtinSoluble.Z in
theorem ArtinAllFieldsProofs.Z.G.levelAboveAll_holds : ArtinAllFieldsProofs.Z.G.LevelAboveAll := by
  unfold ArtinAllFieldsProofs.Z.G.LevelAboveAll
  intro p _
  unfold ArtinAllFieldsProofs.Z.G.LevelAbove
  intro B K _ S T hS w hw
  obtain ⟨v, hv⟩ := ArtinAllFieldsLemmas.ExtensionFieldLevel.exists_over K w
  have hc : v.char = p := by
    refine QPlace.char_eq_of_mem Fact.out ?_
    rw [← hv, Ideal.mem_comap, map_natCast] at hw
    exact hw
  obtain ⟨g, hg⟩ := B.exists_inducedPlace hc
  refine ⟨v, ?_, hv⟩
  by_cases he : g ∈ B.E
  · refine hS.sub (hS.P_sub ?_)
    rw [Base.P, B.placesOf_eq]
    exact ⟨g, by simp [Base.type, he], hg⟩
  · refine (hS.ConjugatePlaces_subset ?_).1
    rw [Base.P, B.placesOf_eq]
    exact ⟨g, by simp [Base.type, he], hg⟩
