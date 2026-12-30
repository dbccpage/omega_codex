import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem regular_pair_quasi_regular : HilbertianFields.RegularPairQuasiRegular := by
  intro R _ _ x y D e x0 hy
  have hx : x ∈ Ideal.span {x, y} := Ideal.subset_span (Set.mem_insert _ _)
  have hy' : y ∈ Ideal.span {x, y} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have pw : ∀ (n : ℕ) z, x ∣ z * y ^ n → x ∣ z := by
    intro n
    induction n with
    | zero => exact fun z h => by rwa [pow_zero, mul_one] at h
    | succ n i => exact fun z h => i z (hy _ (by rwa [pow_succ, ← mul_assoc] at h))
  induction D generalizing e with
  | zero =>
    intro h j hj
    rw [Nat.le_zero.1 hj]
    rw [zero_add, Finset.sum_range_one, pow_zero, mul_one, Nat.sub_self, pow_zero, mul_one] at h
    rw [h]
    exact Ideal.zero_mem _
  | succ D ih =>
    intro h j hj
    have s : ∑ j ∈ Finset.range (D + 1), e (j + 1) * x ^ (j + 1) * y ^ (D + 1 - (j + 1)) =
        x * ∑ j ∈ Finset.range (D + 1), e (j + 1) * x ^ j * y ^ (D - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right]
      ring
    rw [Finset.sum_range_succ', s, pow_zero, mul_one, Nat.sub_zero] at h
    obtain ⟨c, hc⟩ := pw (D + 1) (e 0) ⟨_, (eq_neg_of_add_eq_zero_right h).trans (mul_neg _ _).symm⟩
    rcases j with _ | j
    · rw [hc]
      exact Ideal.mul_mem_right _ _ hx
    rw [hc, mul_assoc, ← mul_add] at h
    have h' := (mul_eq_zero.1 h).resolve_left x0
    have := ih (fun j => e (j + 1) + if j = 0 then c * y else 0) (by
      refine Eq.trans ?_ h'
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => e (j + 1) * x ^ j * y ^ (D - j)), add_assoc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
      · rw [if_neg (Nat.succ_ne_zero i), add_zero]
      · rw [if_pos rfl, Nat.sub_zero]
        ring) j (Nat.le_of_succ_le_succ hj)
    refine (Ideal.add_mem_iff_left _ ?_).1 this
    split_ifs
    · exact Ideal.mul_mem_left _ _ hy'
    · exact Ideal.zero_mem _

end HilbertianFields.HilbertianProofs
