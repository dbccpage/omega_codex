import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality.PullbackDegree

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem fund : FundamentalEquality k F := by
  intro F' _ _ _ _ _ _ _ _
  exact ⟨fun V' => ⟨placeBelow₄ V', rfl⟩, fun V t ht => finsum_ord_algebraMap_uniformizer_eq_finrank F' V t ht⟩

section
variable {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem ord_algebraMap_eq_ramification_mul {V' : Place k F'} {V : Place k F} (h : V'.1.comap (algebraMap F F') = V.1) {t : F}
    (ht : IsUnif V t) (f : F) : ord V' (algebraMap F F' f) = ord V' (algebraMap F F' t) * ord V f :=
  ord_algebraMap_eq_ord_uniformizer_mul_ord h ht f

theorem finsum_pullback_eq_finrank_mul (π : Place k F' → Place k F) (hπ : ∀ V' : Place k F', V'.1.comap (algebraMap F F') = (π V').1)
    (e : Place k F' → ℤ) (he : ∀ (V' : Place k F') (V : Place k F) (t : F), V'.1.comap (algebraMap F F') = V.1 →
      IsUnif V t → e V' = ord V' (algebraMap F F' t))
    (g : Place k F → ℤ) (hg : (Function.support g).Finite) :
    (Function.support fun V' : Place k F' => e V' * g (π V')).Finite ∧
      ∑ᶠ V' : Place k F', e V' * g (π V') = (Module.finrank F F' : ℤ) * ∑ᶠ V : Place k F, g V :=
  finsum_pullback_eq_finrank_mul_finsum π hπ e he g hg
end

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
