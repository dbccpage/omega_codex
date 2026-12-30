import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ModularitySteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.TotallyRealGaloisField

open NumberField

namespace GeneralLinearForms.Examples₂

theorem s_even : St_even := by
  obtain ⟨E, _, _, _, r, hr, re⟩ := s_field 2 (by norm_num)
  obtain ⟨v⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨E, inferInstance, inferInstance, inferInstance, r, hr, ⟨InfinitePlace.embedding_of_isReal (re.isReal v)⟩⟩

end GeneralLinearForms.Examples₂
