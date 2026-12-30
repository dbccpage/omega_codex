import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Model

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup

theorem exists_outerAction [Markings.RiemannLine] {K : Type} [Field K] [CharZero K] {g n : ℕ}
    (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K) (hyp : 2 < 2 * g + n) (X : AnabelianReciprocityLaw.Extension K)
    (curve : X.IsCurve) (type : X.HasType g n) (rational : HasRationalCusps X) :
    ∃ ρ : AnabelianReciprocityLaw.GaloisGroup K →ₜ* Out (ProSurface g n), IsOuterAction X ρ ∧
      ∀ σ, ∃ α φ, outer α = ρ σ ∧ KeepsCusps α ∧ Extends α φ ∧ IharaValue θ σ (outer φ) :=
  let ⟨M⟩ := (AnabelianReciprocityLaw.curveOverIffModel K K X).1 ((AnabelianReciprocityLaw.curveIffCurveOver K X).1 curve)
  Curves.exists_outerAction_of_model M θ hyp type rational

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
