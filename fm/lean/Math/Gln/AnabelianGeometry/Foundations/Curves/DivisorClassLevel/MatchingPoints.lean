import Mathlib

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_numbering_sum_single_eq {α β : Type} (g : ℕ) (Q : Fin g → α) (rp : α → β) (V₀ : Fin g → β)
    (hV : Function.Injective V₀)
    (h : ∑ j, Finsupp.single (rp (Q j)) (1 : ℤ) = ∑ i, Finsupp.single (V₀ i) (1 : ℤ)) :
    ∃ v : Fin g → α, (∀ i, rp (v i) = V₀ i) ∧ ∑ i, Finsupp.single (v i) (1 : ℤ) = ∑ j, Finsupp.single (Q j) (1 : ℤ) := by
  have hex : ∀ i, ∃ j, rp (Q j) = V₀ i := by
    intro i
    by_contra hne
    push Not at hne
    have h1 := congrArg (fun f => f (V₀ i)) h
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, hne, if_false, Finset.sum_const_zero,
      hV.eq_iff] at h1
    simp at h1
  choose J hJ using hex
  have hJinj : Function.Injective J := fun i i' e => hV (by rw [← hJ i, ← hJ i', e])
  have hJbij : Function.Bijective J := ⟨hJinj, Finite.injective_iff_surjective.1 hJinj⟩
  exact ⟨Q ∘ J, hJ, Fintype.sum_bijective J hJbij _ _ (fun i => rfl)⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
