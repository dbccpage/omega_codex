import Mathlib

namespace PadicSections
namespace G

theorem comm_le_coatom {Q : Type} [Group Q] [Group.IsNilpotent Q] {M : Subgroup Q}
    (hM : IsCoatom M) : commutator Q ≤ M := by
  have hN : Subgroup.normalizer (M : Set Q) = ⊤ := by
    by_contra h
    have h1 := Group.normalizerCondition_of_isNilpotent (G := Q) M hM.1.lt_top
    exact h (hM.2 _ h1)
  have hMn : M.Normal := Subgroup.normalizer_eq_top_iff.mp hN
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
    by_contra h
    push Not at h
    exact hM.1 (eq_top_iff.mpr fun x _ => h x)
  have hsup : M ⊔ Subgroup.zpowers g = ⊤ := by
    apply hM.2
    refine lt_of_le_of_ne le_sup_left fun h => hg ?_
    rw [h]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
  exact Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup inferInstance

theorem eq_top_of_sup_commutator_eq_top {Q : Type} [Group Q] [Finite Q] [Group.IsNilpotent Q] {H : Subgroup Q}
    (h : H ⊔ commutator Q = ⊤) : H = ⊤ := by
  apply frattini_nongenerating
  refine eq_top_iff.mpr (h ▸ sup_le_sup_left ?_ H)
  intro x hx
  simp only [frattini, Order.radical, Subgroup.mem_iInf]
  intro M hM
  exact comm_le_coatom hM hx

end G
end PadicSections
