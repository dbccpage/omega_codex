import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.InitialSpans

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem semilinearFixedOrKilled_holds : SemilinearFixedOrKilled := by
  classical
  intro k _ _ p hpF _ V _ _ _ T hT hV
  have hp : 2 ≤ p := hpF.out.two_le
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  set e : ℕ → V := fun i => T^[i] v with he
  have hTe : ∀ i, T (e i) = e (i + 1) := fun i => by
    simp only [he]; rw [Function.iterate_succ_apply']
  have hex := exists_mem_initialSpan (k := k) e
  set r := Nat.find hex with hrdef
  have hr : e r ∈ initialSpan (k := k) e r := Nat.find_spec hex
  have hmin : ∀ m < r, e m ∉ initialSpan (k := k) e m := fun m hm => Nat.find_min hex hm
  have hr0 : r ≠ 0 := by
    intro h0
    have h1 := hr; rw [h0] at h1
    have : initialSpan (k := k) e 0 = ⊥ := by
      simp [initialSpan]
    rw [this, Submodule.mem_bot] at h1
    exact hv h1
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨c, hc0, hcs⟩ := exists_sum_eq_of_mem_initialSpan (k := k) e hr
  have hmr : m < r := by omega
  by_cases hc : ∃ j ≤ m, c j ≠ 0
  · obtain ⟨α, hα0, hαm⟩ := exists_ne_zero_langRecursion_eq_self p hp c m hc
    set a : ℕ → k := fun i => langRecursion p c α i with ha
    refine ⟨∑ i ∈ Finset.range r, a i • e i, ?_, Or.inl ?_⟩
    · intro h0
      rw [hm, Finset.sum_range_succ] at h0
      have ham : a m = α := hαm
      rw [ham] at h0
      have hem : e m = α⁻¹ • (-(∑ i ∈ Finset.range m, a i • e i)) := by
        have h3 : α • e m = -(∑ i ∈ Finset.range m, a i • e i) := by
          rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h0
        rw [← h3, smul_smul, inv_mul_cancel₀ hα0, one_smul]
      apply hmin m hmr
      rw [hem]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (sum_smul_mem_initialSpan e a m))
    · rw [map_sum]
      have h1 : ∑ i ∈ Finset.range r, T (a i • e i) = ∑ i ∈ Finset.range r, a i ^ p • e (i + 1) :=
        Finset.sum_congr rfl fun i _ => by rw [hT, hTe]
      rw [h1, langRecursion_telescoping_sum p c α e r, Finset.sum_range_succ, Finset.sum_range_succ _ r, ← hcs,
        hc0 r le_rfl, zero_smul, add_zero]
      have har : a r = α ^ p := by
        simp only [ha, hm, langRecursion]
        rw [hαm, hc0 (m + 1) (by omega), zero_mul, add_zero]
      simp only [ha] at har ⊢
      rw [har]; abel
  · push Not at hc
    have her : e r = 0 := by
      rw [hcs]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hc i (by have := Finset.mem_range.mp hi; omega), zero_smul]
    refine ⟨e m, ?_, Or.inr ?_⟩
    · intro h0
      exact hmin m hmr (h0 ▸ Submodule.zero_mem _)
    · rw [hTe, ← hm, her]

end FunctionFieldLFunctionRoots
end G
end PadicSections
