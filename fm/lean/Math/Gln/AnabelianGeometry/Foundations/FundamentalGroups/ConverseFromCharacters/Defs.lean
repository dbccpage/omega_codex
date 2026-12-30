import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.SUnits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ConverseFromCharacters

open CapD GenusZeroPrimeToP

variable {K : Type} [Field K]

def HasValueAtPlace₆ (u : ValuationSubring (HE.Cl K)) (a c : HE.Cl K) : Prop := u.valuation (a - c) < 1

def HasFrobeniusOfDegree (p : ℕ) (u : ValuationSubring (HE.Cl K)) (n : ℕ) : Prop := ∃ g : HE.GK K, HE.Fr p g u n

def EqY (p : ℕ) (S : Set (ValuationSubring K)) (y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p) : Prop :=
  ∀ u ∈ closurePlacesOffSet S, ∀ g : HE.GK K, ((y (HE.act g u) : HR.kF (K := K) p) : HE.Cl K) = g (y u)

def RootsOfUnityFixingSubgroup (m : ℕ) : Subgroup (HE.GK K) :=
  (IntermediateField.adjoin K {z : HE.Cl K | z ^ m = 1}).fixingSubgroup

def ChH (p : ℕ) (H : Subgroup (HE.GK K)) (S : Set (ValuationSubring K))
    (y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ¬ p ∣ m → ∃ ch : ↥(H ⊓ RootsOfUnityFixingSubgroup (K := K) m) →* (HE.Cl K)ˣ,
    IsOpen (ch.ker : Set ↥(H ⊓ RootsOfUnityFixingSubgroup (K := K) m)) ∧
    ∀ (g : ↥(H ⊓ RootsOfUnityFixingSubgroup (K := K) m)) (u : ValuationSubring (HE.Cl K)) (n : ℕ), u ∈ closurePlacesOffSet S →
      HE.Fr p (g : HE.GK K) u n → ((ch g : (HE.Cl K)ˣ) : HE.Cl K) = (y u : HE.Cl K) ^ ((p ^ n - 1) / m)

def CharacterConditionOnWholeGroup (p : ℕ) (S : Set (ValuationSubring K)) (y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p) : Prop :=
  ChH p ⊤ S y

def Inf (p : ℕ) (S : Set (ValuationSubring K)) (x : ValuationSubring (HE.Cl K) → HR.kF (K := K) p) : Prop :=
  (x '' closurePlacesOffSet S).Infinite

def HasSUnitsWithPrescribedValues {ka : Type} [Field ka] [Algebra ka K] (p : ℕ) (S : Set (ValuationSubring K))
    (y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ A : K, SUnit (ka := ka) S A ∧
    ∀ u ∈ closurePlacesOffSet S, HasFrobeniusOfDegree p u n → HasValueAtPlace₆ u (algebraMap K (HE.Cl K) A) (y u)

end ConverseFromCharacters

open CapD GenusZeroPrimeToP ConverseFromCharacters

def GL1FunctionOfCharacters : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    ∀ x : ValuationSubring (HE.Cl K) → HR.kF (K := K) p, (∀ u ∈ closurePlacesOffSet S, x u ≠ 0 ∧ x u ≠ 1) →
    EqY p S x → CharacterConditionOnWholeGroup p S x → CharacterConditionOnWholeGroup p S (fun u => 1 - x u) →
    ∃ (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p) (h : HE.Cl K), (∀ g : HE.GK K, g h = h) ∧
      ∀ u ∈ closurePlacesOffSet S, HasValueAtPlace₆ u h (si (x u))

def GL1CharactersOfFunction : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    ∀ (x : ValuationSubring (HE.Cl K) → HR.kF (K := K) p) (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p)
      (h : HE.Cl K), (∀ g : HE.GK K, g h = h) → (∀ u ∈ closurePlacesOffSet S, x u ≠ 0) →
    (∀ u ∈ closurePlacesOffSet S, HasValueAtPlace₆ u h (si (x u))) → EqY p S x ∧ CharacterConditionOnWholeGroup p S x

def ConstantOfFiniteOrderValues : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    ∀ (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) →
    ∀ (y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p) (M : ℕ), 1 ≤ M → ChH p H S y →
    (∀ u ∈ closurePlacesOffSet S, y u ^ M = 1) → ∀ u ∈ closurePlacesOffSet S, ∀ u' ∈ closurePlacesOffSet S, y u = y u'

def KummerOnOpenSubgroup : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite → (∃ V ∈ S, IsPlaceOverConstants (ka := ka) V) →
    ∀ y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p, (∀ u ∈ closurePlacesOffSet S, y u ≠ 0) →
    EqY p S y → CharacterConditionOnWholeGroup p S y → HasSUnitsWithPrescribedValues (ka := ka) p S y

def AgreeOffOfAgreeOffLarger : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    ∀ y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p, (∀ u ∈ closurePlacesOffSet S, y u ≠ 0) →
    EqY p S y → CharacterConditionOnWholeGroup p S y → ∀ (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p) (h : HE.Cl K),
    (∀ g : HE.GK K, g h = h) → ∀ S'' : Set (ValuationSubring K), S''.Finite →
    (∀ u ∈ closurePlacesOffSet S'', HasValueAtPlace₆ u h (si (y u))) → ∀ u ∈ closurePlacesOffSet S, HasValueAtPlace₆ u h (si (y u))

def FunctionOfInfinitelyManyValues : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S S' : Set (ValuationSubring K), S.Finite → S'.Finite → S ⊆ S' →
    ∀ x : ValuationSubring (HE.Cl K) → HR.kF (K := K) p, (∀ u ∈ closurePlacesOffSet S, x u ≠ 0 ∧ x u ≠ 1) →
    EqY p S x → Inf p S x → HasSUnitsWithPrescribedValues (ka := ka) p S' x → HasSUnitsWithPrescribedValues (ka := ka) p S' (fun u => 1 - x u) →
    ∃ (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p) (h : HE.Cl K), (∀ g : HE.GK K, g h = h) ∧
      ∃ S'' : Set (ValuationSubring K), S''.Finite ∧ ∀ u ∈ closurePlacesOffSet S'', HasValueAtPlace₆ u h (si (x u))

def FunctionFieldHasPlace : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∃ V : ValuationSubring K, IsPlaceOverConstants (ka := ka) V

def ConstantsCommonOrder : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K], p.Prime → ∀ T : Set (HR.kF (K := K) p), T.Finite → (∀ c ∈ T, c ≠ 0) →
    ∃ M : ℕ, 1 ≤ M ∧ ∀ c ∈ T, c ^ M = 1

end G
end PadicSections
