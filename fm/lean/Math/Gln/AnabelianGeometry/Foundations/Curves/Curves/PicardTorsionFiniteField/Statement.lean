import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

noncomputable def AbstractDivisorDegree (X : Type) : (X →₀ ℤ) →+ ℤ := degreeAddHom (X := X)

abbrev AbstractPicZero (X : Type) (Pr : AddSubgroup (X →₀ ℤ)) : Type :=
  (AbstractDivisorDegree X).ker ⧸ Pr.addSubgroupOf (AbstractDivisorDegree X).ker

structure AbstractFrobeniusSetting (X : Type) (τ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ)) (Q g : ℕ) :
    Prop where
  two_le : 2 ≤ Q
  fix0 : τ P0 = P0
  degree_principal : ∀ E ∈ Pr, dg E = 0
  principalIffMapPrincipal : ∀ E : X →₀ ℤ, E ∈ Pr ↔ Finsupp.equivMapDomain τ E ∈ Pr
  fin : ∀ m : ℕ, 1 ≤ m → {x : X | (τ ^ m) x = x}.Finite
  per : ∀ x : X, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) x = x
  cnt : ∀ r : ℕ, 1 ≤ r → Cnt (τ ^ r) Pr (Q ^ r) g
  cntK : 1 ≤ g → ∀ r : ℕ, 1 ≤ r →
    ((Eff (τ ^ r) (2 * g - 2)).ncard : ℤ) * ((Q : ℤ) ^ r - 1) =
      (Nat.card (InvariantDegreeZeroClasses (τ ^ r) Pr) : ℤ) * ((Q : ℤ) ^ (r * (g - 1)) - 1) + (Q : ℤ) ^ (r * g) -
        (Q : ℤ) ^ (r * (g - 1))

def AbstractPicZeroPrimeDivisible : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ))
  (Q g : ℕ), AbstractFrobeniusSetting X τ P0 Pr Q g → ∀ l : ℕ, l.Prime → {x : AbstractPicZero X Pr | l • x = 0}.Finite →
    ∀ x : AbstractPicZero X Pr, ∃ y : AbstractPicZero X Pr, l • y = x

def ZetaRootsFromDivisorCounts : Prop := ∀ (l : ℕ) [Fact l.Prime] (Q g : ℕ) (a : ℕ → ℕ → ℕ) (S : ℕ → ℤ)
  (h : ℕ → ℕ), 2 ≤ Q →
  (∀ r : ℕ, 1 ≤ r → a r 0 = 1 ∧
    ∀ n : ℕ, (n : ℤ) * a r n = ∑ m ∈ Finset.Icc 1 n, S (r * m) * a r (n - m)) →
  (∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 2 * g ≤ n + 1 →
    (a r n : ℤ) * ((Q : ℤ) ^ r - 1) = h r * (((Q : ℤ) ^ r) ^ (n + 1 - g) - 1)) →
  (1 ≤ g → ∀ r : ℕ, 1 ≤ r → (a r (2 * g - 2) : ℤ) * ((Q : ℤ) ^ r - 1) =
    h r * ((Q : ℤ) ^ (r * (g - 1)) - 1) + (Q : ℤ) ^ (r * g) - (Q : ℤ) ^ (r * (g - 1))) →
  ∃ s : Multiset (PadicAlgCl l), s.card = 2 * g ∧ (∀ b ∈ s, IsIntegral ℤ b) ∧
    s.prod = (Q : PadicAlgCl l) ^ g ∧ ∀ r : ℕ, 1 ≤ r → (h r : PadicAlgCl l) = (s.map fun b => 1 - b ^ r).prod

def AbstractClassNumberFormula : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ))
  (Q g : ℕ), AbstractFrobeniusSetting X τ P0 Pr Q g → ∀ (l : ℕ) [Fact l.Prime], ∃ s : Multiset (PadicAlgCl l),
    s.card = 2 * g ∧ (∀ b ∈ s, IsIntegral ℤ b) ∧ s.prod = (Q : PadicAlgCl l) ^ g ∧
    ∀ r : ℕ, 1 ≤ r → Finite (InvariantDegreeZeroClasses (τ ^ r) Pr) ∧
      (Nat.card (InvariantDegreeZeroClasses (τ ^ r) Pr) : PadicAlgCl l) = (s.map fun b => 1 - b ^ r).prod

def PadicUnitsCommonPowerNearOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (Q g : ℕ) (s : Multiset (PadicAlgCl l)),
  ¬ l ∣ Q → (∀ b ∈ s, IsIntegral ℤ b) → s.prod = (Q : PadicAlgCl l) ^ g →
    ∃ m : ℕ, 1 ≤ m ∧ ∀ j : ℕ, 1 ≤ j → ∀ b ∈ s, ‖b ^ (m * j) - 1‖ < ‖(l : PadicAlgCl l)‖

def PadicGeomSumNormNearOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (y : PadicAlgCl l),
  ‖y - 1‖ < ‖(l : PadicAlgCl l)‖ → ‖∑ i ∈ Finset.range l, y ^ i‖ = ‖(l : PadicAlgCl l)‖

def TorsionClassesInvariantUnderSomePower : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ))
  (Q g : ℕ), AbstractFrobeniusSetting X τ P0 Pr Q g → ∀ S : Set (AbstractPicZero X Pr), S.Finite → ∀ M : ℕ, 1 ≤ M →
    ∃ m : ℕ, 1 ≤ m ∧ M ∣ m ∧ ∀ x ∈ S, ∃ E : (AbstractDivisorDegree X).ker, Inv (τ ^ m) (E : X →₀ ℤ) ∧
      QuotientAddGroup.mk' (Pr.addSubgroupOf (AbstractDivisorDegree X).ker) E = x

def AbstractNormSurjectiveKernel : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ))
  (Q g : ℕ), AbstractFrobeniusSetting X τ P0 Pr Q g → ∀ l : ℕ, l.Prime → {x : AbstractPicZero X Pr | l • x = 0}.Finite →
    {x : AbstractPicZero X Pr | (l ^ 2) • x = 0}.Finite → ∀ M : ℕ, 1 ≤ M → ∃ m : ℕ, 1 ≤ m ∧ M ∣ m ∧
      ∃ c : ℕ, ¬ l ∣ c ∧ Nat.card (InvariantDegreeZeroClasses (τ ^ (m * l)) Pr) =
        Nat.card (InvariantDegreeZeroClasses (τ ^ m) Pr) * Nat.card {x : AbstractPicZero X Pr | l • x = 0} * c

def AbstractPrimeTorsionCount : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (P0 : X)
  (Pr : AddSubgroup (X →₀ ℤ)) (Q g : ℕ), AbstractFrobeniusSetting X τ P0 Pr Q g → ∀ l : ℕ, l.Prime → ¬ l ∣ Q →
    {x : AbstractPicZero X Pr | l • x = 0}.Finite → {x : AbstractPicZero X Pr | (l ^ 2) • x = 0}.Finite →
      Nat.card {x : AbstractPicZero X Pr | l • x = 0} = l ^ (2 * g)

def DivisibleCoprimeOfDivisiblePrime : Prop := ∀ (A : Type) [AddCommGroup A] (p : ℕ), p.Prime →
  (∀ l : ℕ, l.Prime → l ≠ p → ∀ x : A, ∃ y : A, l • y = x) →
  ∀ N : ℕ, 1 ≤ N → N.Coprime p → ∀ x : A, ∃ y : A, N • y = x

def TorsionCountCoprimeOfPrime : Prop := ∀ (A : Type) [AddCommGroup A] (p d : ℕ), p.Prime →
  (∀ l : ℕ, l.Prime → l ≠ p → (∀ x : A, ∃ y : A, l • y = x) ∧ {x : A | l • x = 0}.Finite ∧
    Nat.card {x : A | l • x = 0} = l ^ d) →
  ∀ N : ℕ, 1 ≤ N → N.Coprime p → {x : A | N • x = 0}.Finite ∧ Nat.card {x : A | N • x = 0} = N ^ d

def PicZeroIsoAbstractPicZero : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → Nonempty (PicardZero k F ≃+ AbstractPicZero (HPlace k F) (Prin k F))

def PlacePermOfAut {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) : Equiv.Perm (HPlace k F) :=
  ⟨HPlace.push s, HPlace.push s.inv, fun V => HPlace.inv_push s V, fun V => HPlace.push_inv s V⟩

def ExistsFiniteFieldModel : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → ∃ p : ℕ, p.Prime ∧ CharP k p ∧ Nonempty (PadicSections.O.FrobeniusModel p k F)

def ModelPlacePermProperties : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  p.Prime → CharP k p → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → ∀ m : PadicSections.O.FrobeniusModel p k F,
    (∀ E ∈ Prin k F, dg E = 0) ∧
    (∀ E : HDiv k F, E ∈ Prin k F ↔ Finsupp.equivMapDomain (PlacePermOfAut m.pi) E ∈ Prin k F) ∧
    (∀ n : ℕ, 1 ≤ n → {V : HPlace k F | (PlacePermOfAut m.pi ^ n) V = V}.Finite) ∧
    (∀ V : HPlace k F, ∃ n : ℕ, 1 ≤ n ∧ (PlacePermOfAut m.pi ^ n) V = V)

def InvariantEffectiveCountLargeDegree : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  p.Prime → CharP k p → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g →
    ∀ m : PadicSections.O.FrobeniusModel p k F, ∀ r : ℕ, 1 ≤ r → Cnt (PlacePermOfAut m.pi ^ r) (Prin k F) ((p ^ m.s) ^ r) g

def InvariantEffectiveCountCanonical : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  p.Prime → CharP k p → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → 1 ≤ g →
    ∀ m : PadicSections.O.FrobeniusModel p k F, ∀ r : ℕ, 1 ≤ r →
      ((Eff (PlacePermOfAut m.pi ^ r) (2 * g - 2)).ncard : ℤ) * (((p ^ m.s : ℕ) : ℤ) ^ r - 1) =
        (Nat.card (InvariantDegreeZeroClasses (PlacePermOfAut m.pi ^ r) (Prin k F)) : ℤ) * (((p ^ m.s : ℕ) : ℤ) ^ (r * (g - 1)) - 1) +
          ((p ^ m.s : ℕ) : ℤ) ^ (r * g) - ((p ^ m.s : ℕ) : ℤ) ^ (r * (g - 1))

end K
end PadicSections
