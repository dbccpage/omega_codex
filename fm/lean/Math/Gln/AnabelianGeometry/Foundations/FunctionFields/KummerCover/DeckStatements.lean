import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Eigenspaces

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.B

def LevelCountOfFixedSpaces : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (g m d : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p),
    Dt ^ (q ^ m) = 1 → IsPrimitiveRoot ζ (q ^ m) →
    (∀ m', m' ≤ m → Module.finrank (PadicAlgCl p)
      (LinearMap.ker (Matrix.toLin' (PadicAlgClMatrix Dt) ^ (q ^ m') - 1)) = d * q ^ m' + 2) →
    Y.DeckEigenspaceLevelDimension q m 1 d Dt ζ

def KummerPolynomialIrreducible : Prop :=
  ∀ (F : Type) [Field F] (q m : ℕ), q.Prime → q ≠ 2 → ∀ a : F, (∀ b : F, b ^ q ≠ a) →
    Irreducible (X ^ (q ^ m) - C a)

def KummerDeckAutomorphism : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (a ζ : F), 0 < n → Irreducible (X ^ n - C a) →
    IsPrimitiveRoot ζ n →
    ∃ σ : AdjoinRoot (X ^ n - C a) ≃ₐ[F] AdjoinRoot (X ^ n - C a),
      σ (AdjoinRoot.root _) = algebraMap F _ ζ * AdjoinRoot.root _ ∧ orderOf σ = n

def ConstantSubsequenceOfFinite : Prop :=
  ∀ (α : Type) [Finite α] (s : ℕ → α), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : α, ∀ i, s (φ i) = a

end H
end PadicSections
