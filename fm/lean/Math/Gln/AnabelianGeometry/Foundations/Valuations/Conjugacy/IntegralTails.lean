import Mathlib

noncomputable section

namespace PadicSections.G
namespace ValConjCore

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def tail (a : ℕ → R) (x : K) (m n : ℕ) : K :=
  ∑ i ∈ Finset.Ico (m + 1) (n + 1), algebraMap R K (a i) * x ^ (i - m)

theorem tail_mul (a : ℕ → R) (x : K) (m n : ℕ) :
    x ^ m * tail a x m n = ∑ i ∈ Finset.Ico (m + 1) (n + 1), algebraMap R K (a i) * x ^ i := by
  unfold tail
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : m ≤ i := by
    have := (Finset.mem_Ico.1 hi).1
    omega
  rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hi']

theorem tail_rel (a : ℕ → R) (x : K) {m n : ℕ} (hmn : m ≤ n)
    (h : ∑ i ∈ Finset.range (n + 1), algebraMap R K (a i) * x ^ i = 0) :
    x ^ m * tail a x m n = -∑ i ∈ Finset.range (m + 1), algebraMap R K (a i) * x ^ i := by
  rw [tail_mul, eq_neg_iff_add_eq_zero, add_comm, Finset.sum_range_add_sum_Ico _ (by omega), h]

theorem tail_integral (a : ℕ → R) (x : K) {m n : ℕ} (hmn : m < n)
    (h : ∑ i ∈ Finset.range (n + 1), algebraMap R K (a i) * x ^ i = 0) :
    IsIntegral R (tail a x m n) := by
  let N : Submodule R K := Submodule.span R (Set.range fun j : Fin n => x ^ (j : ℕ))
  have hmem : ∀ (c : R) (e : ℕ), e < n → algebraMap R K c * x ^ e ∈ N := by
    intro c e he
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)
  have hN : N ≠ ⊥ := by
    intro h0
    have : (1 : K) ∈ N := by
      have := hmem 1 0 (by omega)
      simpa using this
    rw [h0, Submodule.mem_bot] at this
    exact one_ne_zero this
  have hfg : N.FG := Submodule.fg_span (Set.finite_range _)
  refine isIntegral_of_smul_mem_submodule N hN hfg _ fun y hy => ?_
  have hle : N ≤ N.comap (LinearMap.mulLeft R (tail a x m n)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change tail a x m n * x ^ (j : ℕ) ∈ N
    by_cases hj : (j : ℕ) < m
    · unfold tail
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun i hi => ?_
      have := Finset.mem_Ico.1 hi
      rw [mul_assoc, ← pow_add]
      exact hmem _ _ (by omega)
    · have hjm : m ≤ (j : ℕ) := by omega
      have : tail a x m n * x ^ (j : ℕ) =
          -∑ i ∈ Finset.range (m + 1), algebraMap R K (a i) * x ^ (i + ((j : ℕ) - m)) := by
        rw [show x ^ (j : ℕ) = x ^ m * x ^ ((j : ℕ) - m) by
          rw [← pow_add, Nat.add_sub_cancel' hjm], ← mul_assoc, mul_comm _ (x ^ m),
          tail_rel a x hmn.le h, neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, ← pow_add]
      rw [this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
      have := Finset.mem_range.1 hi
      exact hmem _ _ (by omega)
  exact hle hy

end ValConjCore
end PadicSections.G
