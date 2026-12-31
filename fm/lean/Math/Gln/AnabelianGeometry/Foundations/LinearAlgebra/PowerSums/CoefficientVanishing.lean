import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
theorem e1_van {K ι : Type} [Field K] (s : Finset ι) (c x : ι → K) (h : ∀ n, n ≤ s.card → ∑ i ∈ s, c i * x i ^ n = 0) (w : K) :
    ∑ i ∈ s with x i = w, c i = 0 := by
  set p : K[X] := ∏ i ∈ s with x i ≠ w, (X - C (x i)) with hp
  have hd : p.natDegree < s.card + 1 := by
    rw [hp, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  have h1 : ∑ i ∈ s, c i * p.eval (x i) = 0 := by
    simp_rw [fun y => eval_eq_sum_range' hd y, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n hn => ?_
    have := h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
    simp_rw [mul_left_comm _ (p.coeff n)]
    rw [← Finset.mul_sum, this, mul_zero]
  have h2 : p.eval w ≠ 0 := by
    rw [hp, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by
      simpa [sub_eq_zero] using (Finset.mem_filter.1 hi).2.symm
  refine (mul_eq_zero.1 ?_).resolve_right h2
  rw [← h1, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs with e
  · rw [e]
  · rw [hp, eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_filter.2 ⟨hi, e⟩) (by simp), mul_zero]
theorem e1_one {K ι : Type} [Field K] (s : Finset ι) (c x : ι → K) (h : ∀ n, n ≤ s.card → ∑ i ∈ s, c i * x i ^ n = 0) (i : ι) (hi : i ∈ s)
    (hu : ∀ k ∈ s, x k = x i → k = i) : c i = 0 := by
  have := e1_van s c x h (x i)
  rwa [Finset.sum_eq_single_of_mem i (by simp [hi])] at this
  intro k hk hne
  exact absurd (hu k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2) hne
theorem e1_holds : E1 := by
  intro K _ f n₀ h
  ext x
  by_contra hx
  have := e1_one f.support (fun y => f y * (y : K) ^ n₀) (fun y => (y : K)) (fun n _ => by
    have := h (n₀ + n) (by omega)
    simpa [ev, Finsupp.sum, pow_add, mul_assoc] using this) x (by simpa using hx) fun k _ e => Units.ext e
  simp at this
  exact hx this
end PadicSections.G.FunctionFieldLanglands
