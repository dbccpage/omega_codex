import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem layersExist : Step.LayersExist :=
  fun _ _ _ X hX => ⟨X.exists_level, fun Y ℓ _ => hX.nonempty_layer Y ℓ⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
