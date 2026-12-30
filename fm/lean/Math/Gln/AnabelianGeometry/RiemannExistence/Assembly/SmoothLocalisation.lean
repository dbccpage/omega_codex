import Gln.AnabelianGeometry.RiemannExistence.IntermediateStatements

noncomputable section

namespace NonPolarizableAndCovers

theorem smooth_localization_away_mvPolynomial : RiemannExistenceDef4 := by
  intro n h
  have : Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth (MvPolynomial (Fin n) ℂ) (Localization.Away h) := inferInstance
  exact Algebra.Smooth.comp ℂ (MvPolynomial (Fin n) ℂ) (Localization.Away h)

end NonPolarizableAndCovers

end
