import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

theorem towerUnramifiedOutside_holds₂ : ProPGrothendieck.SurfaceActionWeightCriterion.TowerUnramifiedOutside₂ := by
  intro p _ Y k _ _ _ T hT x B hx
  refine ⟨fun ha => hx.1 (IntermediateField.isAlgebraic_iff.2 ha), fun O a ha h => ?_⟩
  obtain ⟨V, hV⟩ := (level_places_extend_and_restrict T ⊤ isOpen_univ).2 O
  have h1 := (valuation_map_lt_one_iff_of_comap_eq₂ _ hV (x - algebraMap k _ a)).1 h
  have h0 : x - algebraMap k _ a ≠ 0 := fun e => hx.1 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  exact (isUniformizer_tower_of_isUniformizer_base T hT O V _ hV ⟨h0, h1, hx.2 V a ha h1⟩).2.2

end ProPGrothendieck.SurfaceActionWeightCriterion
