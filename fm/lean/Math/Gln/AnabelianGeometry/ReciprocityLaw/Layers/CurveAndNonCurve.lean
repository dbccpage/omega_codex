import Gln.AnabelianGeometry.ReciprocityLaw.Statement
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Statements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem bothCasesOccur_of (model : Step.CurveOverIffModel) (curve : Step.CurveIffCurveOver)
    (h : ∀ g n : ℕ, 2 < 2 * g + n →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X X' : Extension K),
        X.IsHyperbolic ∧ X.HasType g n ∧ Nonempty (X.Model K) ∧
        X'.IsHyperbolic ∧ X'.HasType g n ∧ ¬ Nonempty (X'.Model K)) : BothCasesOccur := by
  intro g n hgn
  obtain ⟨K, _, _, X, X', hX⟩ := h g n hgn
  refine ⟨K, inferInstance, inferInstance, X, X', ?_⟩
  rwa [curve K X, curve K X', model K K X, model K K X']

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
