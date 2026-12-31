import Gln.AnabelianGeometry.RiemannExistence.IntermediateStatements

noncomputable section

namespace NonPolarizableAndCovers

theorem finiteEtale_localization_away : RiemannExistenceDef1 := by
  intro R A _ _ f he hf g
  exact ⟨RingHom.Etale.isStableUnderBaseChange.localizationPreserves.away f g _ _ he,
    RingHom.finite_localizationPreserves.away f g _ _ hf⟩

end NonPolarizableAndCovers

end
