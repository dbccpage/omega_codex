import Mathlib

namespace TensorProductLifting.W
variable {k : Type} [NontriviallyNormedField k] {m : ℕ}

def Near (r : ℝ) (g : GL (Fin m) k) : Prop := ∀ i j, ‖(g.val - 1) i j‖ ≤ r
def Up (r : ℝ) (b : GL (Fin m) k) : Prop :=
  (∀ i j, j < i → b.val i j = 0) ∧ ∀ i, ‖b.val i i - 1‖ ≤ r
noncomputable def chi (ψ : AddChar k ℂ) (β : Fin m → k) (g : GL (Fin m) k) : ℂ :=
  ψ (∑ i, β i * (g.val i i - 1))
def diagonalTorusElement (d : Fin m → kˣ) : GL (Fin m) k :=
  ⟨Matrix.diagonal fun i => d i, Matrix.diagonal fun i => ((d i)⁻¹ : kˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩

structure Setup (p : k) (ψ : AddChar k ℂ) (β : Fin m → k) : Prop where
  p0 : p ≠ 0
  p1 : ‖p‖ < 1
  triv : ∀ x, ‖x‖ ≤ 1 → ψ x = 1
  cond : ∃ z, ψ z ≠ 1 ∧ ∀ y : k, 1 < ‖y‖ → ‖z‖ ≤ ‖y‖
  bd : ∀ i, ‖β i * p ^ 2‖ ≤ 1
  sep : ∀ i j, i ≠ j → ‖(β i - β j) * p ^ 2‖ = 1

variable {V : Type} [AddCommGroup V] [Module ℂ V]
def Smooth (π : Representation ℂ (GL (Fin m) k) V) : Prop :=
  ∀ y, ∃ δ > 0, ∀ g, Near δ g → π g y = y
def ker (π : Representation ℂ (GL (Fin m) k) V) (p : k) (ψ : AddChar k ℂ) (β : Fin m → k) :
    Submodule ℂ V := Submodule.span ℂ {v | ∃ b y, Up ‖p‖ b ∧ v = π b y - chi ψ β b • y}
end TensorProductLifting.W

namespace TensorProductLifting
open W
def CongruenceCharacterProperties : Prop :=
  ∀ (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] (m : ℕ) (p : k)
    (ψ : AddChar k ℂ) (β : Fin m → k), Setup p ψ β →
    (∀ g h, Near ‖p‖ g → Near ‖p‖ h → Near ‖p‖ (g * h) ∧ Near ‖p‖ g⁻¹ ∧
      chi ψ β (g * h) = chi ψ β g * chi ψ β h) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin m) k) V), Smooth π →
      (∀ x, (∀ g, Near ‖p‖ g → π g x = chi ψ β g • x) → x ∈ ker π p ψ β → x = 0) ∧
      ((∃ x ≠ 0, ∀ g, Near ‖p‖ g → π g x = chi ψ β g • x) → FiniteDimensional ℂ (V ⧸ ker π p ψ β) →
        ∃ (χ : (Fin m → kˣ) →* ℂˣ) (f : V →ₗ[ℂ] ℂ), f ≠ 0 ∧
          (∀ n y, Up 0 n → f (π n y) = f y) ∧ (∀ d y, f (π (diagonalTorusElement d) y) = χ d * f y) ∧
          (∀ d, Near ‖p‖ (diagonalTorusElement d) → (χ d : ℂ) = chi ψ β (diagonalTorusElement d)) ∧
          ∀ i j, i ≠ j → ∃ u : kˣ, ‖(u : k)‖ = 1 ∧ χ (Pi.mulSingle i u) * (χ (Pi.mulSingle j u))⁻¹ ≠ 1)

def FrobeniusReciprocityEmbedding : Prop :=
  ∀ (k : Type) [NontriviallyNormedField k] (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin m) k) V) (f : V →ₗ[ℂ] ℂ),
    (∀ U : Submodule ℂ V, (∀ g, ∀ v ∈ U, π g v ∈ U) → U = ⊥ ∨ U = ⊤) → f ≠ 0 →
    ∀ y, (∀ g, f (π g y) = 0) → y = 0
end TensorProductLifting
