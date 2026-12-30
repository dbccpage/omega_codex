import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem valuation_sum_eq_max_of_distinct {ι : Type} (V : C.CurvePlace₂) (x : ι → C.F) (s : Finset ι)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ≠ 0 → x j ≠ 0 → V.1.valuation (x i) ≠ V.1.valuation (x j)) :
    (∀ j ∈ s, V.1.valuation (x j) ≤ V.1.valuation (∑ i ∈ s, x i)) ∧
    (∑ i ∈ s, x i = 0 ∨ ∃ j ∈ s, x j ≠ 0 ∧ V.1.valuation (∑ i ∈ s, x i) = V.1.valuation (x j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ≠ 0 → x j ≠ 0 →
        V.1.valuation (x i) ≠ V.1.valuation (x j) := fun i hi j hj =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    obtain ⟨ih1, ih2⟩ := ih hd'
    rw [Finset.sum_insert ha]
    set S := ∑ i ∈ s, x i
    by_cases hxa : x a = 0
    · rw [hxa, zero_add]
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [hxa, map_zero]; exact zero_le'
        · exact ih1 j hj
      · rcases ih2 with h | ⟨j, hj, h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h1, h2⟩
    rcases ih2 with hS | ⟨j0, hj0, hx0, hv0⟩
    · have hz : ∀ j ∈ s, x j = 0 := fun j hj => by
        have := ih1 j hj; rw [hS, map_zero] at this
        exact (Valuation.zero_iff _).1 (le_antisymm this zero_le')
      rw [hS, add_zero]
      refine ⟨fun j hj => ?_, Or.inr ⟨a, Finset.mem_insert_self _ _, hxa, rfl⟩⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_rfl
      · rw [hz j hj, map_zero]; exact zero_le'
    · have hne : V.1.valuation (x a) ≠ V.1.valuation S := by
        rw [hv0]
        exact hd a (Finset.mem_insert_self _ _) j0 (Finset.mem_insert_of_mem hj0)
          (fun h => ha (h ▸ hj0)) hxa hx0
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hT : V.1.valuation (x a + S) = V.1.valuation S := Valuation.map_add_eq_of_lt_right _ hlt
        rw [hT]
        refine ⟨fun j hj => ?_, Or.inr ⟨j0, Finset.mem_insert_of_mem hj0, hx0, hv0⟩⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hlt.le
        · exact ih1 j hj
      · have hT : V.1.valuation (x a + S) = V.1.valuation (x a) := Valuation.map_add_eq_of_lt_left _ hgt
        rw [hT]
        refine ⟨fun j hj => ?_, Or.inr ⟨a, Finset.mem_insert_self _ _, hxa, rfl⟩⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · exact (ih1 j hj).trans hgt.le

end PadicSections.G.Mv
