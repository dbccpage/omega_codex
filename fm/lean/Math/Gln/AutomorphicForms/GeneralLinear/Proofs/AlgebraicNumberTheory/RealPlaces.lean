import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField

namespace GeneralLinearForms.Proofs₂.NumberFieldRealPlaces

theorem main : GeneralLinearForms.NumberFieldPlaces.St_real := by
  intro k k' _ _ _ _ _ hk hu
  refine ⟨fun w => ?_⟩
  rcases InfinitePlace.isUnramified_iff.mp (hu.isUnramified w) with h | h
  · exact h
  · exact absurd (hk.isReal _) (InfinitePlace.not_isReal_iff_isComplex.mpr h)

end GeneralLinearForms.Proofs₂.NumberFieldRealPlaces
