import Gln.AnabelianGeometry.ReciprocityLaw.Layers.CurvesOfType
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroup
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.DirectProduct
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CompatibleLayers

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Layers

theorem exists_model_of_type {g n : ℕ} (h : 2 < 2 * g + n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X : Extension K),
      X.IsHyperbolic ∧ X.HasType g n ∧ Nonempty (X.Model K) := by
  obtain ⟨K, _, _, C, hg, hn⟩ := FieldCurve.exists_of_type g n
  obtain ⟨X, M, rfl, hX⟩ := C.exists_extension_model
  have ht : X.HasType g n := hn ▸ M.hasType hg
  exact ⟨K, ‹_›, ‹_›, X, ⟨⟨g, n, h, ht⟩, hX⟩, ht, ⟨M⟩⟩

theorem exists_model_and_not_model (hc : Step.CompatibleOfCurve) (g n : ℕ) (h : 2 < 2 * g + n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X X' : Extension K),
      X.IsHyperbolic ∧ X.HasType g n ∧ Nonempty (X.Model K) ∧
      X'.IsHyperbolic ∧ X'.HasType g n ∧ ¬ Nonempty (X'.Model K) := by
  obtain ⟨K, _, _, X, hX, ht, hM⟩ := exists_model_of_type h
  have ⟨a, b, c, hp, _⟩ := ht
  have hX' := DirectProduct.isHyperbolic K hp h
  obtain ⟨Y, V, hV⟩ := DirectProduct.exists_hasFiniteConstituent K hp h
  refine ⟨K, ‹_›, ‹_›, X, _, hX, ht, hM, hX', DirectProduct.hasType K hp, ?_⟩
  exact fun ⟨M⟩ => (hc K _ hX' M).not_hasFiniteConstituent Y V hV

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
