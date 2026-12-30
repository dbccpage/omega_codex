import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.MainStatement

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusBasisValuation

variable {K : Type} [Field K] (v : ValuationSubring K)

theorem sum_ge {ι : Type} [DecidableEq ι] (u : ι → K) (s : Finset ι)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u i ≠ 0 → u j ≠ 0 → v.valuation (u i) ≠ v.valuation (u j)) :
    ∀ i ∈ s, v.valuation (u i) ≤ v.valuation (∑ j ∈ s, u j) := by
  suffices H : (∀ i ∈ s, v.valuation (u i) ≤ v.valuation (∑ j ∈ s, u j)) ∧
      ((∑ j ∈ s, u j) = 0 ∨ ∃ i ∈ s, v.valuation (∑ j ∈ s, u j) = v.valuation (u i)) from H.1
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u i ≠ 0 → u j ≠ 0 → v.valuation (u i) ≠ v.valuation (u j) :=
      fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    obtain ⟨h1, h2⟩ := ih hd'
    rw [Finset.sum_insert ha]
    set S := ∑ j ∈ s, u j
    rcases lt_trichotomy (v.valuation (u a)) (v.valuation S) with hl | he | hg
    · rw [Valuation.map_add_eq_of_lt_right _ hl]
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hl.le
        · exact h1 i hi
      · rcases h2 with h0 | ⟨i, hi, hi'⟩
        · exact absurd hl (by rw [h0, map_zero]; exact not_lt_zero)
        · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, hi'⟩
    · rcases h2 with h0 | ⟨i, hi, hi'⟩
      · have hua : u a = 0 := by
          rw [h0, map_zero] at he; exact (Valuation.zero_iff _).1 he
        rw [hua, h0, add_zero]
        refine ⟨fun i hi => ?_, Or.inl rfl⟩
        rw [map_zero]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hua, map_zero]
        · have := h1 i hi; rwa [h0, map_zero] at this
      · by_cases hua : u a = 0
        · rw [hua, zero_add]
          refine ⟨fun j hj => ?_, Or.inr ⟨i, Finset.mem_insert_of_mem hi, hi'⟩⟩
          rcases Finset.mem_insert.1 hj with rfl | hj
          · rw [hua, map_zero]; exact zero_le
          · exact h1 j hj
        · by_cases hui : u i = 0
          · exfalso; apply hua
            rw [hui, map_zero] at hi'; rw [hi'] at he; exact (Valuation.zero_iff _).1 he
          · exact absurd (he.trans hi') (hd a (Finset.mem_insert_self a s) i
              (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)) hua hui)
    · rw [Valuation.map_add_eq_of_lt_left _ hg]
      refine ⟨fun i hi => ?_, Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · exact (h1 i hi).trans hg.le

theorem ordOne_val {t t' : K} (ht : InverseFrobeniusLinearOrders.OrdOne v t) (ht' : InverseFrobeniusLinearOrders.OrdOne v t') : v.valuation t' = v.valuation t :=
  le_antisymm (ht.2 t' ht'.1) (ht'.2 t ht.1)

theorem orderAtLeast_iff_valuation_le_zpow {t : K} (ht : InverseFrobeniusLinearOrders.OrdOne v t) (x : K) (m : ℤ) :
    InverseFrobeniusLinearOrders.OrderAtLeast₃ v x m ↔ v.valuation x ≤ v.valuation t ^ m :=
  ⟨fun h => h t ht, fun h t' ht' => by rw [ordOne_val v ht ht']; exact h⟩

end FrobeniusBasisValuation
end G
end PadicSections
