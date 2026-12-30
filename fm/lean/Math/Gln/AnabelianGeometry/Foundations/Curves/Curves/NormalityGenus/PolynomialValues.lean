import Mathlib

noncomputable section

namespace PadicSections
namespace V

section
variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : ValuationSubring F)

theorem valuationSubring_valuation_const_eq_one (hK : ∀ a : K, algebraMap K F a ∈ V) {a : K} (ha : a ≠ 0) :
    V.valuation (algebraMap K F a) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hK a)
  have h2 := (V.valuation_le_one_iff _).2 (hK a⁻¹)
  by_contra hne
  have hlt := mul_lt_one_of_lt_of_le (lt_of_le_of_ne h1 hne) h2
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuationSubring_valuation_const_le_one (hK : ∀ a : K, algebraMap K F a ∈ V) (a : K) :
    V.valuation (algebraMap K F a) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (hK a)

theorem v_poly_le (hK : ∀ a : K, algebraMap K F a ∈ V) (x : F)
    (hs : 1 ≤ V.valuation x) (p : Polynomial K) :
    V.valuation (p.eval₂ (algebraMap K F) x) ≤ V.valuation x ^ p.natDegree := by
  rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun n hn => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  calc V.valuation (algebraMap K F (p.coeff n)) * V.valuation x ^ n ≤ 1 * V.valuation x ^ p.natDegree :=
        mul_le_mul' (valuationSubring_valuation_const_le_one V hK _)
          (pow_le_pow_right₀ hs (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))
    _ = _ := one_mul _

theorem v_poly_eq (hK : ∀ a : K, algebraMap K F a ∈ V) (x : F)
    (hs : 1 < V.valuation x) {p : Polynomial K} (hp : p ≠ 0) :
    V.valuation (p.eval₂ (algebraMap K F) x) = V.valuation x ^ p.natDegree := by
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  have hs0 : V.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    Valuation.map_add_eq_of_lt_right]
  · rw [Algebra.smul_def, map_mul, map_pow, valuationSubring_valuation_const_eq_one V hK hlc, one_mul]
  · rw [Algebra.smul_def, map_mul, map_pow, valuationSubring_valuation_const_eq_one V hK hlc, one_mul]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hs0) fun n hn => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    calc V.valuation (algebraMap K F (p.coeff n)) * V.valuation x ^ n ≤ 1 * V.valuation x ^ n :=
          mul_le_mul' (valuationSubring_valuation_const_le_one V hK _) le_rfl
      _ = V.valuation x ^ n := one_mul _
      _ < V.valuation x ^ p.natDegree := pow_lt_pow_right₀ hs (Finset.mem_range.1 hn)

theorem v_sum_le_exists {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → F) :
    ∃ i ∈ s, V.valuation (∑ j ∈ s, f j) ≤ V.valuation (f i) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun j => V.valuation (f j)) hs
  exact ⟨i, hi, Valuation.map_sum_le _ fun j hj => hmax j hj⟩

theorem v_sum_pow_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → F) (n : ℕ)
    (B : V.ValueGroup) (h : ∀ i, V.valuation (f i) ^ n ≤ B) :
    V.valuation (∑ i, f i) ^ n ≤ B := by
  obtain ⟨i, -, hi⟩ := v_sum_le_exists V Finset.univ Finset.univ_nonempty f
  exact le_trans (pow_le_pow_left₀ zero_le hi n) (h i)

theorem v_sum_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F) {i0 : ι}
    (hi0 : i0 ∈ s) (hne : V.valuation (f i0) ≠ 0)
    (h : ∀ j ∈ s, j ≠ i0 → V.valuation (f j) < V.valuation (f i0)) :
    V.valuation (∑ j ∈ s, f j) = V.valuation (f i0) := by
  rw [← Finset.add_sum_erase s f hi0]
  apply Valuation.map_add_eq_of_lt_left
  exact Valuation.map_sum_lt _ hne fun j hj => h j (Finset.mem_of_mem_erase hj)
    (Finset.ne_of_mem_erase hj)

end

end V
end PadicSections
