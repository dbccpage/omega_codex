import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.UnitCondition

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem apply_eq_of_isPrincipalUnitCondition_of_pow_apply_eq (p : ℕ) [Fact p.Prime] [CharP A p] [IsAlgClosed A] (W : ValuationSubring A)
    {h : GaloisClosureAutGroup E A} (hU : IsPrincipalUnitCondition W h) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : A) ≠ 0) {a : A}
    (ha : (h ^ n) a = a) : h a = a := by
  have : NeZero (n : A) := ⟨hn⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n A)
    (Polynomial.degree_cyclotomic_pos n A hn1).ne'
  have hζ : IsPrimitiveRoot ζ n := Polynomial.isRoot_cyclotomic_iff.mp hζr
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζh : h ζ = ζ := by
    have hx : (h ζ * ζ⁻¹) ^ n = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul, inv_one]
    have := root_of_unity_eq_one_of_charP_of_sub_one_lt_one p W hn hx (hU ζ hζ0)
    exact (mul_inv_eq_one₀ hζ0).mp this
  have hpow : ∀ i : ℕ, (h ^ (i + 1)) a = h ((h ^ i) a) := by
    intro i; rw [pow_succ', AlgEquiv.mul_apply]
  let c : ℕ → A := fun j => ∑ i ∈ Finset.range n, ζ ^ (i * j) * (h ^ i) a
  have h1 : ∀ j, ζ ^ j * h (c j) = c j := by
    intro j
    let F : ℕ → A := fun i => ζ ^ (i * j) * (h ^ i) a
    have e1 : ζ ^ j * h (c j) = ∑ i ∈ Finset.range n, F (i + 1) := by
      simp only [c, F, map_sum, map_mul, map_pow, hζh, Finset.mul_sum, hpow]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, ← pow_add]; ring_nf
    have e2 : F n = F 0 := by
      simp only [F]
      rw [pow_mul, hζ.pow_eq_one, one_pow, ha]; simp
    have e3 := Finset.sum_range_succ' F n
    rw [Finset.sum_range_succ, e2] at e3
    rw [e1]
    show _ = ∑ i ∈ Finset.range n, F i
    exact (add_right_cancel e3).symm
  have h2 : ∀ j, 1 ≤ j → j < n → c j = 0 := by
    intro j hj1 hjn
    by_contra hc
    have hη : ζ ^ j ≠ 0 := pow_ne_zero _ hζ0
    have e : h (c j) * (c j)⁻¹ = (ζ ^ j)⁻¹ := by
      have : h (c j) = (ζ ^ j)⁻¹ * c j := by
        calc h (c j) = (ζ ^ j)⁻¹ * (ζ ^ j * h (c j)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hη, one_mul]
          _ = (ζ ^ j)⁻¹ * c j := by rw [h1]
      rw [this, mul_inv_cancel_right₀ hc]
    have hx : ((ζ ^ j)⁻¹) ^ n = 1 := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
    have hr := root_of_unity_eq_one_of_charP_of_sub_one_lt_one p W hn hx (by rw [← e]; exact hU _ hc)
    have : ζ ^ j = 1 := inv_eq_one.mp hr
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) hjn this
  have h3 : ∑ j ∈ Finset.range n, c j = (n : A) * a := by
    simp only [c]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i hi hi0
      rw [← Finset.sum_mul]
      have hne : ζ ^ i ≠ 1 :=
        hζ.pow_ne_one_of_pos_of_lt hi0 (Finset.mem_range.mp hi)
      have : ∑ j ∈ Finset.range n, ζ ^ (i * j) = 0 := by
        simp only [pow_mul]
        rw [geom_sum_eq hne n, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
          zero_div]
      rw [this, zero_mul]
  have h4 : ∑ j ∈ Finset.range n, c j = c 0 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    intro j hj hj0
    exact h2 j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj)
  have h5 : h (c 0) = c 0 := by
    have := h1 0; rwa [pow_zero, one_mul] at this
  rw [← h4, h3, map_mul, map_natCast] at h5
  exact mul_left_cancel₀ hn h5

end G
end PadicSections
