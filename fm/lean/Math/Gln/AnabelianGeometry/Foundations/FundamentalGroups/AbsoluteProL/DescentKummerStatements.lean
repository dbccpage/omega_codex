import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.PrincipalDivisorDivisibility

noncomputable section

namespace PadicSections
namespace G

def GeometricFixedField : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → B.IsFunField ka K →
    ∀ y : M ka K l, (∀ g ∈ geometricSubgroup ka K l, g y = y) → (y : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K

def absOneRoots (ka K : Type) [Finite ka] [Field K] (l : ℕ) (ε : ℕ → M ka K l) : Prop :=
  (∀ c, IsPrimitiveRoot (ε c) (l ^ c)) ∧ (∀ c, ε (c + 1) ^ l = ε c) ∧
    ∀ c, (ε c : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K)

def CompatiblePrimePowerRootsOfUnityExist : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → B.IsFunField ka K → ∃ ε : ℕ → M ka K l, absOneRoots ka K l ε

def FrobeniusLiftExists : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → B.IsFunField ka K → ∃ ph : Gal ka K l, ActsAs ka K l ph 1

def KummerGeneratorsExist : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → B.IsFunField ka K →
    ∀ ε : ℕ → M ka K l, absOneRoots ka K l ε →
    ∀ (c : ℕ) (ch : Gal ka K l →* Multiplicative (ZMod (l ^ c))),
      IsOpen (ch.ker : Set (Gal ka K l)) →
      ∃ y : M ka K l, y ≠ 0 ∧ ((y ^ (l ^ c) : M ka K l) : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K ∧
        ∀ g ∈ geometricSubgroup ka K l, g y = ε c ^ (Multiplicative.toAdd (ch g)).val * y

def FrobeniusDivisorData : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → B.IsFunField ka K →
    ∀ ph : Gal ka K l, ActsAs ka K l ph 1 →
    ∃ (X : Type) (τ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (dv : M ka K l → X →₀ ℤ),
      (∀ f g : M ka K l, (f : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K → (g : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K →
        f ≠ 0 → g ≠ 0 → dv (f * g) = dv f + dv g) ∧
      (∀ f : M ka K l, (f : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K → f ≠ 0 → dv f ∈ Pr) ∧
      (∀ E ∈ Pr, ∃ f : M ka K l, (f : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K ∧ f ≠ 0 ∧ dv f = E) ∧
      (∀ f : M ka K l, (f : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K → f ≠ 0 →
        dv (ph f) = Finsupp.equivMapDomain τ (dv f)) ∧
      (∀ f : M ka K l, (f : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K → f ≠ 0 → dv f = 0 →
        ∀ n : ℕ, 1 ≤ n → ∃ u : M ka K l, (u : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K ∧ u ^ n = f) ∧
      (∀ x : X, ∃ d : ℕ, 1 ≤ d ∧ (τ ^ d) x = x) ∧
      absOneWeil τ Pr (Nat.card ka) l

end G
end PadicSections

end
