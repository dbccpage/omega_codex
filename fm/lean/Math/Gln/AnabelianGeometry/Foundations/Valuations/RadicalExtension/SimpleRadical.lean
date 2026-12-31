import Gln.AnabelianGeometry.Foundations.Valuations.RadicalExtension.DistinctValuations

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem mem_iff_mem_on_adjoin_radical (W W' : ValuationSubring A) (F : IntermediateField E A)
    (hagree : ∀ x ∈ F, x ∈ W ↔ x ∈ W') {t z : A} (ht : t ∈ F) (htv : W.valuation t < 1)
    (hpar : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n)
    {N : ℕ} (hN : 1 ≤ N) (hz : z ^ N = t) {x : A} (hx : x ∈ IntermediateField.adjoin F {z}) :
    x ∈ W ↔ x ∈ W' := by
  obtain ⟨a, ha, rfl⟩ := exists_sum_pow_of_mem_adjoin_radical F ht hN hz hx
  have hN0 : N ≠ 0 := by omega
  have hFN : ∀ i, (a i * z ^ i) ^ N ∈ F := by
    intro i
    rw [mul_pow, ← pow_mul, mul_comm i N, pow_mul, hz]
    exact mul_mem (pow_mem (ha i) N) (pow_mem ht i)
  have hcond : ∀ V : ValuationSubring A, (∀ y ∈ F, y ∈ V ↔ y ∈ W) →
      ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j → a i * z ^ i ≠ 0 →
        a j * z ^ j ≠ 0 →
        ¬ ((a i * z ^ i) / (a j * z ^ j) ∈ V ∧ (a j * z ^ j) / (a i * z ^ i) ∈ V) := by
    intro V hV i hi j hj hij hfi hfj hu
    apply valuation_radical_terms_ne W F htv hpar hz a ha (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) hij hfi hfj
    rw [← div_mem_and_div_mem_iff_valuation_eq W hfi hfj]
    have h1 := (valuationSubring_pow_mem_iff₂ V (u := (a i * z ^ i) / (a j * z ^ j)) hN0).mpr hu.1
    have h2 := (valuationSubring_pow_mem_iff₂ V (u := (a j * z ^ j) / (a i * z ^ i)) hN0).mpr hu.2
    have hq1 : ((a i * z ^ i) / (a j * z ^ j)) ^ N ∈ F := by
      rw [div_pow]; exact F.div_mem (hFN i) (hFN j)
    have hq2 : ((a j * z ^ j) / (a i * z ^ i)) ^ N ∈ F := by
      rw [div_pow]; exact F.div_mem (hFN j) (hFN i)
    exact ⟨(valuationSubring_pow_mem_iff₂ W hN0).mp ((hV _ hq1).mp h1),
      (valuationSubring_pow_mem_iff₂ W hN0).mp ((hV _ hq2).mp h2)⟩
  rw [sum_mem_iff_of_distinct_valuations W _ (fun i => a i * z ^ i) (hcond W fun _ _ => Iff.rfl),
    sum_mem_iff_of_distinct_valuations W' _ (fun i => a i * z ^ i) (hcond W' fun y hy => (hagree y hy).symm)]
  refine forall₂_congr fun i _ => ?_
  rw [← valuationSubring_pow_mem_iff₂ W hN0, ← valuationSubring_pow_mem_iff₂ W' hN0]
  exact hagree _ (hFN i)

end G
end PadicSections
