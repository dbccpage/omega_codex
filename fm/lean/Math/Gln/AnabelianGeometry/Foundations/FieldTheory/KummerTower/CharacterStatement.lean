import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders

noncomputable section

namespace PadicSections
namespace G

open B

def isKummerCharacterAtLevel {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    (z : ℕ → k) (c : ℕ) (f : L) (χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod (l ^ c))) : Prop :=
  ∀ (σ : A ≃ₐ[L] A) (y : A), y ^ (l ^ c) = algebraMap L A f →
    σ y = algebraMap L A (algebraMap k L (z c)) ^ (Multiplicative.toAdd (χ σ)).val * y

def hilbert90EveryCharacterIsKummer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z → ∀ c : ℕ,
    ∀ χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod (l ^ c)), Continuous χ →
      ∃ f : L, f ≠ 0 ∧ isKummerCharacterAtLevel z c f χ

def existsKummerCharacter : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z → ∀ c : ℕ,
    ∀ f : L, f ≠ 0 → ∃ χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod (l ^ c)), Continuous χ ∧
      isKummerCharacterAtLevel z c f χ

def kummerCharacterInertiaOrder : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ z : ℕ → k, twRoots k l z →
    ∀ cz : HPlace k L → (A ≃ₐ[L] A), isTameInertiaGenerator (l := l) z cz → ∀ c : ℕ, ∀ f : L, f ≠ 0 →
    ∀ χ : (A ≃ₐ[L] A) →* Multiplicative (ZMod (l ^ c)), isKummerCharacterAtLevel z c f χ →
      ∀ V, Multiplicative.toAdd (χ (cz V)) = ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V : ℤ) : ZMod (l ^ c))

def principalDivisorDegreeZero : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ f : L, f ≠ 0 →
      (Function.support (fun V : HPlace k L => PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V)).Finite ∧
        ∑ᶠ V : HPlace k L, PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V = 0

def picZeroDivisibleResidues : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twTowHyp k L A l (∅ : Set (HPlace k L)) → ∀ c : ℕ,
    ∀ g : HPlace k L → ZMod (l ^ c), (Function.support g).Finite → ∑ᶠ V, g V = 0 →
      ∃ f : L, f ≠ 0 ∧ ∀ V, ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V : ℤ) : ZMod (l ^ c)) = g V

end G
end PadicSections

end
