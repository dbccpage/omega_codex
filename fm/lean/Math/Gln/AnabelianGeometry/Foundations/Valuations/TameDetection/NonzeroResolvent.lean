import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.Resolvents

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

private theorem geom_sum_primitiveRoot_pow_eq_zero {r : ℕ} (hr : r.Prime) {η : A} (hη : IsPrimitiveRoot η r)
    {j : ℕ} (hj0 : 0 < j) (hjr : j < r) : ∑ k ∈ Finset.range r, (η ^ j) ^ k = 0 := by
  have hcop : Nat.Coprime j r :=
    (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr (Nat.not_dvd_of_pos_of_lt hj0 hjr))
  exact (hη.pow_of_coprime j hcop).geom_sum_eq_zero hr.one_lt

theorem sum_mul_eigenvalueResolvent_eq (g : A ≃ₐ[E] A) {r : ℕ} (hr : r.Prime) {ζ : A}
    (hζ : IsPrimitiveRoot ζ r) (a : A) :
    ∑ k ∈ Finset.range r, (ζ ^ k - 1) * EigenvalueResolvent g r a (ζ ^ k) = (r : A) * (g a - a) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hr.ne_zero
  have hη : IsPrimitiveRoot ζ⁻¹ r := hζ.inv
  unfold EigenvalueResolvent
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hc : ∀ i ∈ Finset.range r, ∑ k ∈ Finset.range r, (ζ ^ k - 1) * (((ζ ^ k)⁻¹) ^ i * (g ^ i) a)
      = ((∑ k ∈ Finset.range r, (ζ * ζ⁻¹ ^ i) ^ k) - ∑ k ∈ Finset.range r, (ζ⁻¹ ^ i) ^ k) * (g ^ i) a := by
    intro i _
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul]
    rw [show (ζ ^ k)⁻¹ ^ i = ζ⁻¹ ^ (i * k) by rw [inv_pow, ← pow_mul, ← inv_pow, Nat.mul_comm]]
    ring
  rw [Finset.sum_congr rfl hc]
  obtain ⟨n, hn⟩ : ∃ n, r = n + 2 := ⟨r - 2, by have := hr.two_le; omega⟩
  have hrest : ∀ i ∈ Finset.range n, ((∑ k ∈ Finset.range r, (ζ * ζ⁻¹ ^ (i + 2)) ^ k) -
      ∑ k ∈ Finset.range r, (ζ⁻¹ ^ (i + 2)) ^ k) * (g ^ (i + 2)) a = 0 := by
    intro i hi
    have hi' : i + 2 < r := by rw [Finset.mem_range] at hi; omega
    have e : ζ * ζ⁻¹ ^ (i + 2) = ζ⁻¹ ^ (i + 1) := by
      rw [pow_succ, ← mul_assoc, mul_comm ζ, mul_assoc, mul_inv_cancel₀ hζ0, mul_one]
    rw [e, geom_sum_primitiveRoot_pow_eq_zero hr hη (by omega) (by omega), geom_sum_primitiveRoot_pow_eq_zero hr hη (by omega) hi']
    simp
  conv_lhs => rw [hn, Finset.sum_range_succ', Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (by simpa [hn] using hrest)]
  rw [← hn]
  have e1 : ζ * ζ⁻¹ ^ (0 + 1) = 1 := by rw [zero_add, pow_one, mul_inv_cancel₀ hζ0]
  rw [e1, geom_sum_primitiveRoot_pow_eq_zero hr hη (j := 0 + 1) (by omega) (by omega)]
  simp only [pow_zero, mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    zero_add, pow_one, AlgEquiv.one_apply]
  rw [hζ.geom_sum_eq_zero hr.one_lt]
  ring

theorem exists_eigenvalueResolvent_ne_zero (g : A ≃ₐ[E] A) {r : ℕ} (hr : r.Prime) (hr0 : (r : A) ≠ 0) {ζ : A}
    (hζ : IsPrimitiveRoot ζ r) {a : A} (hga : g a ≠ a) :
    ∃ k : ℕ, 0 < k ∧ k < r ∧ EigenvalueResolvent g r a (ζ ^ k) ≠ 0 := by
  by_contra hno
  push Not at hno
  have h := sum_mul_eigenvalueResolvent_eq g hr hζ a
  rw [Finset.sum_eq_zero] at h
  · exact hga (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hr0))
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [hno k hk0 (Finset.mem_range.mp hk), mul_zero]

end G
end PadicSections
