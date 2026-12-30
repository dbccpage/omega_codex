import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonStatement
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.DegreeOfPlaces

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOrbitSums

open KummerReductionSourceData HE

variable {k K : Type} [Field k] [Field K] [Algebra k K] {F : Type} [Field F]
  [Algebra (AlgebraicClosure k) F]

def Off (ι : K →+* F) (S : Set (ValuationSubring K)) : Type :=
  {V : B.HPlace (AlgebraicClosure k) F // V.1.comap ι ∉ S}

def Orb (ι : K →+* F) (S : Set (ValuationSubring K)) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) : Type :=
  Quot fun V W : Off (k := k) ι S => ∃ i : ℕ, (B.HPlace.push s)^[i] V.1 = W.1

def dO {ι : K →+* F} {S : Set (ValuationSubring K)} {s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F}
    (O : Orb (k := k) ι S s) : ℕ :=
  Function.minimalPeriod (B.HPlace.push s) (Quot.out O).1

def cO {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData k p) (Q : ℕ) (ι : K →+* F)
    (S : Set (ValuationSubring K)) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (b : K)
    (O : Orb (k := k) ι S s) : PadicAlgCl p :=
  om.om (ConstantBaseChange.residueValue (Quot.out O).1 (ι b) ^ ((Q ^ dO O - 1) / (Q - 1)))

def Hyp (p : ℕ) (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (S : Set (ValuationSubring K)) (n : ℕ) (F : Type) [Field F] [Algebra (AlgebraicClosure k) F]
    (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (b : K) : Prop :=
  B.IsFunField k K ∧ S.Finite ∧ S.Nonempty ∧ S ⊆ PlacesOverSubfield (K := K) k ∧ 1 ≤ n ∧
  ConstantBaseChange.IsConstantBaseChange k K (Nat.card k ^ n) F ι s ∧ b ≠ 0 ∧
  ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1

def FixedPlaceSumEqPowerSum : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (S : Set (ValuationSubring K)) (n : ℕ) (F : Type) [Field F] [Algebra (AlgebraicClosure k) F]
    (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (b : K), Hyp p k K S n F ι s b →
    ∀ (om : TeichmullerMapData k p) (m : ℕ), 1 ≤ m →
      (∀ j : ℕ, {O : Orb (k := k) ι S s | dO O = j}.Finite) ∧ (∀ O : Orb (k := k) ι S s, 1 ≤ dO O) ∧
      ∑ᶠ (V : B.HPlace (AlgebraicClosure k) F) (_ : (B.HPlace.push s)^[m] V = V ∧ V.1.comap ι ∉ S),
          om.om (ConstantBaseChange.residueValue V (ι b) ^ ((Nat.card k ^ (n * m) - 1) / (Nat.card k ^ n - 1))) =
        EffectiveDivisorNewtonIdentity.powSum dO (cO om (Nat.card k ^ n) ι S s b) m

def EffectiveDivisorSumVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (S : Set (ValuationSubring K)) (n : ℕ) (F : Type) [Field F] [Algebra (AlgebraicClosure k) F]
    (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (b : K), Hyp p k K S n F ι s b →
    ∀ g : ℤ, B.IsGenus k K g →
    (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card k ^ n - 1)) →
    ∀ (om : TeichmullerMapData k p) (N : ℕ), 2 * g - 2 + (CharacterLPolynomial.placeSetDegree k S : ℤ) < N →
      EffectiveDivisorNewtonIdentity.effSum dO (cO om (Nat.card k ^ n) ι S s b) N = 0

def EffectiveDivisorSumIntegral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (S : Set (ValuationSubring K)) (n : ℕ) (F : Type) [Field F] [Algebra (AlgebraicClosure k) F]
    (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (b : K), Hyp p k K S n F ι s b →
    ∀ (om : TeichmullerMapData k p) (N : ℕ),
      EffectiveDivisorNewtonIdentity.effSum dO (cO om (Nat.card k ^ n) ι S s b) N ∈
        Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card k ^ n))

def LPolynomialBoundOfNewton : Prop :=
  ConstantBaseChange.ConstantBaseChangeProperties → ConstantBaseChange.ConstantBaseChangeExists → EffectiveDivisorNewtonIdentity.EulerProductNewtonIdentity → FixedPlaceSumEqPowerSum → EffectiveDivisorSumVanishing → EffectiveDivisorSumIntegral → CharacterLPolynomial.RamifiedSUnitLPolynomialBound

end FrobeniusOrbitSums
end G
end PadicSections
