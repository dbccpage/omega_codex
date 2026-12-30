import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Dyadic
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicCocycle
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Rigidity

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
variable (riemann : Forms.Rigidity.RiemannExistence) (fillings : Weights.FillingsExist)
include riemann fillings

theorem not_keeps_of_hasModelNear {K : Type} [Field K] [NumberField K] {X : Extension K}
    {v : Place K} (hX : X.IsHyperbolic) (h : X.HasModelNear v) (Γ : Cut X.Δ) : ¬ X.Keeps Γ :=
  Dyadic.not_keeps Dyadic.essentialCocyclesExist fillings hX h (rigidity _ Γ)

theorem nodalIsNotCurveAt : NodalIsNotCurveAt :=
  fun _ _ _ _ _ hX h ⟨Γ, hΓ, _⟩ => not_keeps_of_hasModelNear riemann fillings hX h Γ hΓ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
