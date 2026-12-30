import Mathlib.Data.Fintype.EquivFin

open Finset

namespace Science.TreeHopfAlgebras

theorem exists_equiv_of_map_univ_eq {α β γ : Type*} [Fintype α] [Fintype β] {f : α → γ} {g : β → γ}
    (h : univ.val.map f = univ.val.map g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  refine ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq ?_, Equiv.ofFiberEquiv_map _⟩
  have := congrArg (Multiset.count c) h
  simpa only [Multiset.count_map, Fintype.card_subtype, eq_comm] using! this

end Science.TreeHopfAlgebras
