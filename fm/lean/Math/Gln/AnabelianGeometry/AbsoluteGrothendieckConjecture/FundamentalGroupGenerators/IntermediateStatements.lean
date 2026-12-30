import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Statement

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section

def GeneratedByInertiaElements (k : Type) [Field k] [CharZero k] : Prop := ∀ (L : Type) [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    [IsGalois (RatFunc k) L] [Algebra k L] [IsScalarTower k (RatFunc k) L] (D1 : Finset k),
    ∃ (D : Finset k) (g : k → (L ≃ₐ[RatFunc k] L)), D1 ⊆ D ∧
      (∀ d ∈ D, ∃ V : Place k L, LiesOver V (X - C d) ∧ Keeps (g d) V) ∧ Subgroup.closure (g '' (D : Set k)) = ⊤
def IntegralClosurePrimitiveElement : Prop := ∀ (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [FiniteDimensional (RatFunc ℂ) L]
    [IsGalois (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L],
    ∃ (R : Subalgebra ℂ L) (ρ : (L ≃ₐ[RatFunc ℂ] L) →* (R ≃ₐ[ℂ] R)) (x y : R) (F : ℂ[X][X]) (Δ : ℂ[X]),
      (x : L) = algebraMap (RatFunc ℂ) L RatFunc.X ∧ (∀ (g : L ≃ₐ[RatFunc ℂ] L) (f : R), (ρ g f : L) = g f) ∧
      Prim ρ x y F Δ ∧
      ∀ P : R →ₐ[ℂ] ℂ, ∃ V : Place ℂ L, ∀ z : L, z ∈ V.1 ↔ ∃ a b : R, P b ≠ 0 ∧ z * b = a
def St_Cut : Prop := GeneratedByInertiaElements ℂ → ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], Cardinal.mk k = Cardinal.continuum → GeneratedByInertiaElements k
def Desc_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (Q : Type) [Group Q] [Finite Q]
    (φ : (Ω ≃ₐ[M] Ω) →* Q) (S : Finset (Place k M)), IsLocallyConstant φ → Function.Surjective φ →
    (∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → CurveSurfaceGroup.Ine V O δ → φ δ = 1) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc k) L) (_ : FiniteDimensional (RatFunc k) L)
      (_ : IsGalois (RatFunc k) L) (_ : Algebra k L) (_ : IsScalarTower k (RatFunc k) L) (_ : Algebra M L)
      (_ : IsScalarTower (RatFunc k) M L) (_ : IsScalarTower k M L) (ψ : (L ≃ₐ[M] L) →* Q), Function.Surjective ψ ∧
      ∀ (V : Place k M) (W : Place k L) (δ : L ≃ₐ[M] L), V ∉ S → W.1.comap (algebraMap M L) = V.1 → Keeps δ W → ψ δ = 1
def Fin_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (L : Type) [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    [IsGalois (RatFunc k) L] [Algebra k L] [IsScalarTower k (RatFunc k) L] [Algebra M L]
    [IsScalarTower (RatFunc k) M L] [IsScalarTower k M L] (Q : Type) [Group Q] (ψ : (L ≃ₐ[M] L) →* Q)
    (S : Finset (Place k M)), GeneratedByInertiaElements k → S.Nonempty → (∀ V : Place k M, LiesOverInfty V → V ∈ S) → Function.Surjective ψ →
    (∀ (V : Place k M) (W : Place k L) (δ : L ≃ₐ[M] L), V ∉ S → W.1.comap (algebraMap M L) = V.1 → Keeps δ W → ψ δ = 1) →
    ∃ y : Fin (2 * gen k M + S.card - 1) → Q, Subgroup.closure (Set.range y) = ⊤
def Rec_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [A : Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (P : Place k M),
    ∃ (A' : Algebra (RatFunc k) M) (_ : @FiniteDimensional (RatFunc k) M _ _ A'.toModule)
      (_ : @IsScalarTower k (RatFunc k) M _ A'.toSMul _),
      @gen k _ M _ A' _ = @gen k _ M _ A _ ∧ ∀ V : Place k M, @LiesOverInfty k _ M _ A' _ V → V = P

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators
