import Mathlib

namespace PadicSections
namespace G

def IsFieldDescentData (Si N : Type) [Group Si] [Field N] [MulSemiringAction Si N] (k1 : Subfield N) : Prop :=
  (∀ (s : Si), ∀ x ∈ k1, s • x ∈ k1) ∧
  (∀ x ∈ k1, ∃ f : Polynomial N, f ≠ 0 ∧ (∀ i, f.coeff i ∈ k1 ∧ ∀ s : Si, s • f.coeff i = f.coeff i) ∧
    f.eval x = 0) ∧
  Subfield.closure ((k1 : Set N) ∪ {x | ∀ s : Si, s • x = x}) = ⊤

def FixedElementsSpanField : Prop := ∀ (Si N : Type) [Group Si] [Field N] [MulSemiringAction Si N] (k1 : Subfield N),
  IsFieldDescentData Si N k1 →
  Submodule.span k1 {x : N | ∀ s : Si, s • x = x} = ⊤ ∧
  (∀ (m : ℕ) (U : Submodule k1 (Fin m → N)), (∀ (s : Si), ∀ v ∈ U, s • v ∈ U) → FiniteDimensional k1 U →
    ∃ B : Finset (Fin m → N), (∀ v ∈ B, ∀ s : Si, s • v = v) ∧
      LinearIndependent k1 (fun v : B => (v : Fin m → N)) ∧ Submodule.span k1 (B : Set (Fin m → N)) = U) ∧
  (∀ (r m : ℕ) (A : Matrix (Fin r) (Fin m) N) (y : Fin r → N),
    (∀ i j, A i j ∈ k1 ∧ ∀ s : Si, s • A i j = A i j) → (∀ i, y i ∈ k1 ∧ ∀ s : Si, s • y i = y i) →
    (∃ x : Fin m → N, (∀ j, x j ∈ k1) ∧ A.mulVec x = y) →
    ∃ x : Fin m → N, (∀ j, x j ∈ k1 ∧ ∀ s : Si, s • x j = x j) ∧ A.mulVec x = y) ∧
  (Set.Infinite {x : N | x ∈ k1 ∧ ∀ s : Si, s • x = x} →
    ∀ (m : ℕ) (U : Submodule k1 (Fin m → N)), (∀ (s : Si), ∀ v ∈ U, s • v ∈ U) → FiniteDimensional k1 U →
    ∀ P : Finset (Submodule k1 (Fin m → N)), (∀ W ∈ P, W < U) →
    ∃ v ∈ U, (∀ s : Si, s • v = v) ∧ ∀ W ∈ P, v ∉ W)

end G
end PadicSections
