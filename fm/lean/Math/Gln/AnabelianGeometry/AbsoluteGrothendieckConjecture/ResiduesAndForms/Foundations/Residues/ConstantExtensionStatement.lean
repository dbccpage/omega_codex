import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

def constExt (k k' : Type*) [Field k] [Field k'] [Algebra k k'] : RatFunc k →+* RatFunc k' :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k k'))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k k').injective))

def constExt_eq_ratMap : Prop :=
  ∀ (k k' : Type*) [Field k] [Field k'] [CharZero k] [Algebra k k'] (g : RatFunc k),
    constExt k k' g = ratMap k' g

section ConstExt

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

structure IsConstExt (k k' : Type*) [Field k] [Field k'] [Algebra k k'] {F F' : Type*} [Field F]
    [Field F'] [Algebra (RatFunc k) F] [Algebra k F] [Algebra (RatFunc k') F'] [Algebra k' F']
    (ι : F →+* F') : Prop where
  base : ∀ g : RatFunc k, ι (algebraMap (RatFunc k) F g) = algebraMap (RatFunc k') F' (constExt k k' g)
  const : ∀ c : k, ι (algebraMap k F c) = algebraMap k' F' (algebraMap k k' c)
  deg : Module.finrank (RatFunc k') F' = Module.finrank (RatFunc k) F

def Over (ι : F →+* F') (V' : Place k' F') (V : Place k F) : Prop :=
  V'.1.comap ι = V.1

def existsUnique_over : Prop :=
  ∀ {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'} (hι : IsConstExt k k' ι) (V : Place k F),
    ∃! V' : Place k' F', Over ι V' V

def placeResidueOver : Prop :=
  ∀ {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V) (f : F),
    placeResidue V' (ι f) = algebraMap k k' (placeResidue V f)

def placeResidueNotOver : Prop :=
  ∀ {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'} (h : ∀ V : Place k F, ¬ Over ι V' V) (f : F),
    placeResidue V' (ι f) = 0

def exists_not_over : Prop :=
  ∀ {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'} (hι : IsConstExt k k' ι) {s : k'} (hs : Transcendental k s),
    ∃ V' : Place k' F', ∀ V : Place k F, ¬ Over ι V' V

def isUnif_over : Prop :=
  ∀ {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V) {t : F} (ht : IsUnif V t),
    IsUnif V' (ι t)

def valuation_lt_one_over : Prop :=
  ∀ {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V) (f : F),
    V'.1.valuation (ι f) < 1 ↔ V.1.valuation f < 1

def valuation_le_pow_over : Prop :=
  ∀ {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F} (h : Over ι V' V) {t : F} (ht : IsUnif V t) (f : F) (n : ℕ),
    V'.1.valuation (ι f) ≤ V'.1.valuation (ι t) ^ n ↔ V.1.valuation f ≤ V.1.valuation t ^ n

def finsumPlaceResidueConstExt : Prop :=
  ∀ {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F'] [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'} (hι : IsConstExt k k' ι) (f : F),
    ∑ᶠ V' : Place k' F', placeResidue V' (ι f) = algebraMap k k' (∑ᶠ V : Place k F, placeResidue V f)

end ConstExt

def isConstExt_ratFunc : Prop :=
  ∀ (k k' : Type*) [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k],
    IsConstExt k k' (F := RatFunc k) (F' := RatFunc k') (constExt k k')

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
