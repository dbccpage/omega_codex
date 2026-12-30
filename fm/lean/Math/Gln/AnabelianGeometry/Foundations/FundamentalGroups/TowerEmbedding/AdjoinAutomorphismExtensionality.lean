import Mathlib

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem adjoin_algEquiv_eq_one_of_fixes {F AA : Type} [Field F] [Field AA] [Algebra F AA] (s : Set AA)
    (σ : adjoin F s ≃ₐ[F] adjoin F s)
    (h : ∀ x (hx : x ∈ s), σ ⟨x, subset_adjoin F s hx⟩ = ⟨x, subset_adjoin F s hx⟩) : σ = 1 := by
  apply AlgEquiv.ext
  rintro ⟨y, hy⟩
  show σ ⟨y, hy⟩ = ⟨y, hy⟩
  refine adjoin_induction F (p := fun y hy => σ ⟨y, hy⟩ = ⟨y, hy⟩) h ?_ ?_ ?_ ?_ hy
  · intro x
    have : (⟨algebraMap F AA x, IntermediateField.algebraMap_mem _ x⟩ : adjoin F s) = algebraMap F _ x := rfl
    rw [this]
    exact σ.commutes x
  · intro x y hx hy h1 h2
    have := map_add σ ⟨x, hx⟩ ⟨y, hy⟩
    rw [h1, h2] at this
    exact this
  · intro x hx h1
    have := map_inv₀ σ ⟨x, hx⟩
    rw [h1] at this
    exact this
  · intro x y hx hy h1 h2
    have := map_mul σ ⟨x, hx⟩ ⟨y, hy⟩
    rw [h1, h2] at this
    exact this

end G
end PadicSections
