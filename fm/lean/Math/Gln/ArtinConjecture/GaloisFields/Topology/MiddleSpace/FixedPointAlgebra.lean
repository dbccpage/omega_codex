import Mathlib

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.FixedPointAlgebra
open Matrix

def Reflection : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (n : ℕ) (ζ : PadicAlgCl p), IsPrimitiveRoot ζ p →
  ∀ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p), (∀ i j, ‖γ i j‖ ≤ 1) → γ ^ p = 1 →
    (∀ i j, ‖(γ - 1 - diagonal (Function.update (0 : Fin (n + 1) → PadicAlgCl p) (Fin.last n) (ζ - 1))) i j‖ ≤
      ‖(p : PadicAlgCl p)‖) →
    (γ - 1).rank ≤ 1

def ReflectionTwo : Prop :=
  ∀ (n : ℕ) (ζ : PadicAlgCl 2), IsPrimitiveRoot ζ 2 →
  ∀ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl 2), (∀ i j, ‖γ i j‖ ≤ 1) → γ ^ 2 = 1 →
    (∀ i j, ‖(γ - 1 - diagonal (Function.update (0 : Fin (n + 1) → PadicAlgCl 2) (Fin.last n) (ζ - 1))) i j‖ ≤
      ‖(2 : PadicAlgCl 2)‖) →
    (γ - 1).rank ≤ 1

def Standard : Prop :=
  ∀ (F : Type) [Field F] (O : Subring F) (N : ℕ) (ζ : F), ζ ≠ 1 → ∀ v : Fin N → F, (∀ i, ∃ o ∈ O, v i = (ζ - 1) * o) →
    ∃ u : Fin N → F, (∀ i, u i ∈ O) ∧
      fromBlocks (1 : Matrix (Fin N) (Fin N) F) (replicateCol (Fin 1) u) (0 : Matrix (Fin 1) (Fin N) F) (1 : Matrix (Fin 1) (Fin 1) F) *
        fromBlocks (1 : Matrix (Fin N) (Fin N) F) (replicateCol (Fin 1) v) (0 : Matrix (Fin 1) (Fin N) F) (diagonal fun _ => ζ) =
      fromBlocks (1 : Matrix (Fin N) (Fin N) F) (0 : Matrix (Fin N) (Fin 1) F) (0 : Matrix (Fin 1) (Fin N) F) (diagonal fun _ => ζ) *
        fromBlocks (1 : Matrix (Fin N) (Fin N) F) (replicateCol (Fin 1) u) (0 : Matrix (Fin 1) (Fin N) F) (1 : Matrix (Fin 1) (Fin 1) F)

end ArtinGalois.FixedPointAlgebra
