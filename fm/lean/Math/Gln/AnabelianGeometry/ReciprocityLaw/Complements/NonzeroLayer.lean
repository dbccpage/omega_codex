import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalWeights

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open Weights

theorem nonzeroLayer (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime]
    (hX : X.IsHyperbolic) : ∃ (Y : X.Level) (V : Y.Layer ℓ), V.N ≠ 0 := by
  obtain ⟨Y, X', -, ⟨F⟩, hX'⟩ := fillingsExist K X hX ⊤
  obtain ⟨V⟩ := hX.nonempty_layer Y ℓ
  exact ⟨Y, V, DualBasis.rank_ne_zero hX' (Filling.topLayer F V)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
