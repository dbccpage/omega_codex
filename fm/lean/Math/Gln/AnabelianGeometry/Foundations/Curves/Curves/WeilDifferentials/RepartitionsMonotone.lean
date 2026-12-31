import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

theorem mem_repartitions_iff {k F : Type u} [Field k] [Field F] [Algebra k F] (D : HDiv k F)
    (a : HPlace k F → F) : a ∈ RrA D ↔ ∀ (V : HPlace k F) (t : F), IsUnif V t →
      V.1.valuation (a V) ≤ V.1.valuation t ^ (-(D V)) := Iff.rfl

theorem repartitions_le_of_le {k F : Type u} [Field k] [Field F] [Algebra k F] {D D' : HDiv k F}
    (h : D ≤ D') : RrA D ≤ RrA D' := by
  intro a ha
  rw [mem_repartitions_iff] at ha ⊢
  intro V t ht
  refine (ha V t ht).trans ?_
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  exact zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (neg_le_neg (h V))

theorem repartitionSpace_sup : RepartitionSpaceSup.{u} := by
  intro k F _ _ _ D D'
  classical
  apply le_antisymm
  · intro a ha
    rw [mem_repartitions_iff] at ha
    let S : Set (HPlace k F) := {V | D' V ≤ D V}
    rw [← Set.indicator_self_add_compl S a]
    apply Submodule.add_mem_sup
    · rw [mem_repartitions_iff]
      intro V t ht
      by_cases hV : V ∈ S
      · rw [Set.indicator_of_mem hV]
        have h1 := ha V t ht
        rwa [Finsupp.sup_apply, max_eq_left (show D' V ≤ D V from hV)] at h1
      · rw [Set.indicator_of_notMem hV, map_zero]
        exact zero_le
    · rw [mem_repartitions_iff]
      intro V t ht
      by_cases hV : V ∈ Sᶜ
      · rw [Set.indicator_of_mem hV]
        have hV' : D V ≤ D' V := le_of_lt (not_le.mp hV)
        have h1 := ha V t ht
        rwa [Finsupp.sup_apply, max_eq_right hV'] at h1
      · rw [Set.indicator_of_notMem hV, map_zero]
        exact zero_le
  · exact sup_le (repartitions_le_of_le le_sup_left) (repartitions_le_of_le le_sup_right)

end K
end PadicSections
