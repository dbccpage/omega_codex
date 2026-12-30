import Mathlib

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RatFun

variable {k : Type*} [Field k] [CharZero k]

def ratDeriv (g : RatFunc k) : RatFunc k :=
  algebraMap k[X] (RatFunc k) (derivative g.num * g.denom - g.num * derivative g.denom) /
    (algebraMap k[X] (RatFunc k) g.denom) ^ 2

def ratDeriv_algebraMap : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] (f : k[X]),
    ratDeriv (algebraMap k[X] (RatFunc k) f) = algebraMap k[X] (RatFunc k) (derivative f)

def ratDeriv_add : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] (g h : RatFunc k),
    ratDeriv (g + h) = ratDeriv g + ratDeriv h

def ratDeriv_mul : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] (g h : RatFunc k),
    ratDeriv (g * h) = ratDeriv g * h + g * ratDeriv h

def poleOrd (p : k[X]) (g : RatFunc k) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors g.denom).count p

def ordAt (p : k[X]) (g : RatFunc k) : ℤ :=
  ((UniqueFactorizationMonoid.normalizedFactors g.num).count p : ℤ) -
    ((UniqueFactorizationMonoid.normalizedFactors g.denom).count p : ℤ)

def poleCofactor (p : k[X]) (g : RatFunc k) : k[X] :=
  g.denom /ₘ p ^ poleOrd p g

def IsPrincipalNum (p : k[X]) (g : RatFunc k) (R : k[X]) : Prop :=
  R.degree < (p ^ poleOrd p g).degree ∧ p ^ poleOrd p g ∣ g.num - R * poleCofactor p g

def existsUnique_principalNum : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k),
    ∃! R : k[X], IsPrincipalNum p g R

def principalNum (p : k[X]) (g : RatFunc k) : k[X] :=
  if h : ∃ R : k[X], IsPrincipalNum p g R then h.choose else 0

def principalNum_spec : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k),
    IsPrincipalNum p g (principalNum p g)

def eq_principal_add : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k),
    ∃ S : k[X], g = algebraMap k[X] (RatFunc k) (principalNum p g) /
        algebraMap k[X] (RatFunc k) (p ^ poleOrd p g) +
      algebraMap k[X] (RatFunc k) S / algebraMap k[X] (RatFunc k) (poleCofactor p g)

def res (p : k[X]) (g : RatFunc k) : k :=
  (principalNum p g).coeff ((p ^ poleOrd p g).natDegree - 1)

def resInfty (g : RatFunc k) : k :=
  -((g.num %ₘ g.denom).coeff (g.denom.natDegree - 1))

def res_X_sub_C_div_pow : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] (a : k) (h : k[X]) {m : ℕ} (hm : 1 ≤ m),
    res (X - C a) (algebraMap k[X] (RatFunc k) h / algebraMap k[X] (RatFunc k) ((X - C a) ^ m)) =
      (hasseDeriv (m - 1) h).eval a

def res_X_sub_C_inv : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] (a : k),
    res (X - C a) (algebraMap k[X] (RatFunc k) (X - C a))⁻¹ = 1

def ratMap (L : Type*) [Field L] [Algebra k L] (g : RatFunc k) : RatFunc L :=
  algebraMap L[X] (RatFunc L) (g.num.map (algebraMap k L)) /
    algebraMap L[X] (RatFunc L) (g.denom.map (algebraMap k L))

def res_eq_sum_roots : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] (L : Type*) [Field L] [Algebra k L] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (hs : (p.map (algebraMap k L)).Splits) (g : RatFunc k),
    algebraMap k L (res p g) =
      ∑ α ∈ (p.map (algebraMap k L)).roots.toFinset, res (X - C α) (ratMap L g)

def res_eq_zero_of_not_dvd : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k) (h : ¬ p ∣ g.denom),
    res p g = 0

def sum_res_add_resInfty : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] (g : RatFunc k),
    ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors g.denom).toFinset, res p g +
      resInfty g = 0

def res_ratDeriv : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (g : RatFunc k),
    res p (ratDeriv g) = 0

def resInfty_ratDeriv : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] (g : RatFunc k),
    resInfty (ratDeriv g) = 0

def res_dlog : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) {g : RatFunc k} (hg : g ≠ 0),
    res p (ratDeriv g / g) = (p.natDegree : k) * (ordAt p g : k)

def resInfty_dlog : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {g : RatFunc k} (hg : g ≠ 0),
    resInfty (ratDeriv g / g) = ((g.denom.natDegree : ℤ) - (g.num.natDegree : ℤ) : ℤ)

end RatFun

section FunField

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def Place : Type _ :=
  {V : ValuationSubring F // (∀ c : k, algebraMap k F c ∈ V) ∧ V ≠ ⊤}

variable {k F}

def LiesOver (V : Place k F) (p : k[X]) : Prop :=
  V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) < 1

def LiesOverInfty (V : Place k F) : Prop :=
  1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)

def liesOverInfty_iff : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F),
    LiesOverInfty V ↔ ¬ ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p

def liesOver_unique : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F) {p q : k[X]} (hp : p.Monic) (hpi : Irreducible p) (hq : q.Monic) (hqi : Irreducible q) (h1 : LiesOver V p) (h2 : LiesOver V q),
    p = q

def finite_liesOver : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p),
    {V : Place k F | LiesOver V p}.Finite

def finite_liesOverInfty : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F],
    {V : Place k F | LiesOverInfty V}.Finite

def baseRes (V : Place k F) (g : RatFunc k) : k :=
  if h : ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p then res h.choose g
  else resInfty g

def IsCut (V : Place k F) (f e : F) : Prop :=
  ((e - 1) * f ∈ V.1 ∧ algebraMap (RatFunc k) F RatFunc.X ^ 2 * ((e - 1) * f) ∈ V.1) ∧
    ∀ W : Place k F, W ≠ V →
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) →
        e * f ∈ W.1 ∧ algebraMap (RatFunc k) F RatFunc.X ^ 2 * (e * f) ∈ W.1

def exists_isCut : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F) (f : F),
    ∃ e : F, IsCut V f e

def placeResidue (V : Place k F) (f : F) : k :=
  if h : ∃ e : F, IsCut V f e then baseRes V (Algebra.trace (RatFunc k) F (h.choose * f))
  else 0

def placeResidueEqOfIsCut : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F) {f e : F} (h : IsCut V f e),
    placeResidue V f = baseRes V (Algebra.trace (RatFunc k) F (e * f))

def placeResidueAdd : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F) (f g : F),
    placeResidue V (f + g) = placeResidue V f + placeResidue V g

def placeResidueSmul : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F) (c : k) (f : F),
    placeResidue V (c • f) = c * placeResidue V f

def sumPlaceResidueLiesOver : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (f : F),
    ∀ hfin : {V : Place k F | LiesOver V p}.Finite, ∑ V ∈ hfin.toFinset, placeResidue V f =
      res p (Algebra.trace (RatFunc k) F f)

def sumPlaceResidueLiesOverInfty : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (f : F),
    ∀ hfin : {V : Place k F | LiesOverInfty V}.Finite, ∑ V ∈ hfin.toFinset, placeResidue V f =
      resInfty (Algebra.trace (RatFunc k) F f)

def finiteSupportPlaceResidue : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (f : F),
    (Function.support fun V : Place k F => placeResidue V f).Finite

def functionFieldResidueTheorem₂ : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (f : F),
    ∑ᶠ V : Place k F, placeResidue V f = 0

def ExtendsRatFuncDeriv (D : Derivation k F F) : Prop :=
  ∀ g : RatFunc k, D (algebraMap (RatFunc k) F g) = algebraMap (RatFunc k) F (ratDeriv g)

def existsUniqueExtendsRatFuncDeriv : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F],
    ∃! D : Derivation k F F, ExtendsRatFuncDeriv D

variable (k F) in
def dx : Derivation k F F :=
  if h : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D then h.choose else 0

def IsUnif (V : Place k F) (t : F) : Prop :=
  t ≠ 0 ∧ V.1.valuation t < 1 ∧ ∀ a : F, V.1.valuation a < 1 → V.1.valuation a ≤ V.1.valuation t

def exists_isUnif : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F),
    ∃ t : F, IsUnif V t

def dxNeZeroOfIsUnif : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F) {t : F} (ht : IsUnif V t),
    dx k F t ≠ 0

def IsRegularAt (V : Place k F) (f : F) : Prop :=
  ∃ t : F, IsUnif V t ∧ dx k F t ≠ 0 ∧ f / dx k F t ∈ V.1

def placeResidueOfIsRegularAt : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F) {f : F} (h : IsRegularAt V f),
    placeResidue V f = 0

def placeResidueDx : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (V : Place k F) (g : F),
    placeResidue V (dx k F g) = 0

def placeResidueDlog : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] [IsAlgClosed k] (V : Place k F) {t u : F} (ht : IsUnif V t) (hu : u ∈ V.1) (hu1 : V.1.valuation u = 1) (n : ℤ),
    placeResidue V (dx k F (t ^ n * u) / (t ^ n * u)) = n

def exists_value : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] [IsAlgClosed k] (V : Place k F) {g : F} (hg : g ∈ V.1),
    ∃ c : k, V.1.valuation (g - algebraMap k F c) < 1

def placeResidueMulDlog : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] [IsAlgClosed k] (V : Place k F) {t g : F} (ht : IsUnif V t) {c : k} (hc : V.1.valuation (g - algebraMap k F c) < 1),
    placeResidue V (g * dx k F t / t) = c

def placeResidueUniqueness₂ : Prop :=
  ∀ {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] [IsAlgClosed k] (V : Place k F) (φ : F →ₗ[k] k) (h1 : ∀ f : F, IsRegularAt V f → φ f = 0) (h2 : ∀ g : F, φ (dx k F g) = 0) {t : F} (ht : IsUnif V t) (h3 : φ (dx k F t / t) = 1) (f : F),
    φ f = placeResidue V f

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
