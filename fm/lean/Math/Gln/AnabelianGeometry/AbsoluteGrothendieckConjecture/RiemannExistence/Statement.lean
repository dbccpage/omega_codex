import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Statement

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

def RiemannExistenceForLine : Prop := ∀ (m : ℕ) (a : Fin m → ℂ) (G : Type) [Group G] [Finite G] (g : Fin m → G),
    Function.Injective a → Subgroup.closure (Set.range g) = ⊤ →
    ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℂ) L) (_ : FiniteDimensional (RatFunc ℂ) L)
      (_ : IsGalois (RatFunc ℂ) L) (_ : Algebra ℂ L) (_ : IsScalarTower ℂ (RatFunc ℂ) L),
      Nonempty ((L ≃ₐ[RatFunc ℂ] L) ≃* G) ∧
      ∀ (c : ℂ) (V : Place ℂ L) (δ : L ≃ₐ[RatFunc ℂ] L), (∀ i : Fin m, a i ≠ c) → LiesOver V (X - C c) →
        CurveFundamentalGroupGenerators.Keeps δ V → δ = 1

end AbsoluteGrothendieck.RiemannExistenceFunctionRing
