import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Statement

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

def Fld_Cut : Prop := ∀ (G : Type) [Group G] [Finite G] (D : Set ℂ), HasRing G D →
    ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℂ) L) (_ : FiniteDimensional (RatFunc ℂ) L)
      (_ : IsGalois (RatFunc ℂ) L) (_ : Algebra ℂ L) (_ : IsScalarTower ℂ (RatFunc ℂ) L),
      Nonempty ((L ≃ₐ[RatFunc ℂ] L) ≃* G) ∧
      ∀ (c : ℂ) (V : Place ℂ L) (δ : L ≃ₐ[RatFunc ℂ] L), c ∉ D → LiesOver V (X - C c) → CurveFundamentalGroupGenerators.Keeps δ V → δ = 1

end AbsoluteGrothendieck.RiemannExistenceFunctionRing
