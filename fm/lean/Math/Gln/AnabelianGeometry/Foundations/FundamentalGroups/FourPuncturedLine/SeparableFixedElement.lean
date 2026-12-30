import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace SeparableFixedElements

open IntermediateField Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [Algebra.IsAlgebraic k L]

theorem sepFix (E : IntermediateField k L) (x : L) (hx : IsSeparable k x)
    (h : ∀ σ : L ≃ₐ[k] L, (∀ e ∈ E, σ e = e) → σ x = x) : x ∈ E := by
  classical
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := k) E
  have : IsAlgClosure E L := ⟨inferInstance, inferInstance⟩
  have hxE : IsSeparable E x := IsSeparable.tower_top E hx
  have hint : IsIntegral E x := hxE.isIntegral
  have hroot : ∀ y ∈ (minpoly E x).aroots L, y = x := by
    intro y hy
    have hy0 : aeval y (minpoly E x) = 0 := (mem_aroots.mp hy).2
    have hm : minpoly E x = minpoly E y :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hy0 (minpoly.monic hint)
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := L)).mp hm
    have hfix := h (τ.restrictScalars k) (fun e he => by
      simpa using τ.commutes ⟨e, he⟩)
    have h1 : τ y = τ x := by
      rw [AlgEquiv.restrictScalars_apply] at hfix
      rw [hfix]; exact hτ
    exact τ.injective h1
  have hnd : ((minpoly E x).aroots L).Nodup := nodup_roots (Polynomial.Separable.map hxE)
  have hcard : ((minpoly E x).aroots L).card = (minpoly E x).natDegree :=
    IsAlgClosed.card_aroots_eq_natDegree
  have hle : ((minpoly E x).aroots L).card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hnd]
    calc (((minpoly E x).aroots L).toFinset).card ≤ ({x} : Finset L).card := by
          apply Finset.card_le_card
          intro y hy
          simpa using hroot y (Multiset.mem_toFinset.mp hy)
      _ = 1 := by simp
  have hpos := minpoly.natDegree_pos hint
  have h1 : (minpoly E x).natDegree = 1 := by omega
  obtain ⟨e, he⟩ := minpoly.natDegree_eq_one_iff.mp h1
  rw [← he]; exact e.2

end SeparableFixedElements
end G
end PadicSections
