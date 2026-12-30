import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Statement

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable (k F)
def PullbackProperties : Prop := ∀ (F' : Type) [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
    [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']
    (f v : F), f * dx k F v ∈ WW (0 : Dv k F) ↔
      algebraMap F F' f * dx k F' (algebraMap F F' v) ∈ WW (0 : Dv k F')
def CurveUniqueness : Prop := ∀ (F' : Type) [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
    [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F'],
  gen k F ≤ gen k F' ∧ (2 ≤ gen k F → gen k F' = gen k F → Module.finrank F F' = 1)
def AutomorphismActionOnRegularForms : Prop := ∀ σ : F ≃ₐ[k] F,
  (∀ f v : F, f * dx k F v ∈ WW (0 : Dv k F) → σ f * dx k F (σ v) ∈ WW (0 : Dv k F)) ∧
  (2 ≤ gen k F → σ ≠ 1 → (∀ z ∈ rat k F, σ z = z) →
    ∀ f v : F, f * dx k F v ∈ WW (0 : Dv k F) → σ f * dx k F (σ v) = -(f * dx k F v))
def ExistsCompleteCurveInstance : Prop := ∀ (g : ℕ) (q : Polynomial k) (y : F), q.Separable → q.natDegree = 2 * g + 1 →
  y ^ 2 = algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) q) → (RatFunc k)⟮y⟯ = ⊤ → gen k F = g
variable {F} in
def EveryGenusOccurs : Prop := ∀ g : ℕ, ∃ (F : Type) (_ : Field F) (_ : Algebra (RatFunc k) F)
  (_ : FiniteDimensional (RatFunc k) F) (_ : Algebra k F) (_ : IsScalarTower k (RatFunc k) F), gen k F = g

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
