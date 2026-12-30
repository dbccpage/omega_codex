import Mathlib

namespace PadicSections
namespace G
namespace KoenigInverseSequence

open CategoryTheory

theorem exists_compatible_sequence_of_finite (X : ℕ → Type) [hf : ∀ n, Finite (X n)] [hn : ∀ n, Nonempty (X n)]
    (f : ∀ n, X (n + 1) → X n) : ∃ s : ∀ n, X n, ∀ n, f n (s (n + 1)) = s n := by
  let F : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (C := Type) (X := X) (fun n => TypeCat.ofHom (f n))
  have : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => hf j.unop
  have : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => hn j.unop
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => s (Opposite.op n), fun n => ?_⟩
  have h := hs (homOfLE (Nat.le_add_right n 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact h

end KoenigInverseSequence
end G
end PadicSections
