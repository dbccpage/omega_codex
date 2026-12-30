import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement

namespace AbsoluteGrothendieck

theorem pow_eq_sum_one_add_pow_mul_choose {S : Type} [CommRing S] (π : S) (i : ℕ) :
    π ^ i = ∑ l ∈ Finset.range (i + 1),
      (1 + π) ^ l * ((((-1 : ℤ) ^ (i - l) * (i.choose l : ℤ)) : ℤ) : S) := by
  have h := add_pow (1 + π) (-1 : S) i
  have e : 1 + π + -1 = π := by ring
  rw [e] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem sum_range_ite {M : Type} [AddCommMonoid M] (g : ℕ → M) {i N : ℕ} (hi : i < N) :
    ∑ l ∈ Finset.range (i + 1), g l = ∑ l ∈ Finset.range N, if l ≤ i then g l else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

theorem basis_change_one_add_pi_pow : basisChangeOneAddPiPow := by
  intro S _ _ A π N b hπ0 hπ1 hbA hb
  set x := ∑ i ∈ Finset.range N, π ^ i * b i with hx
  let c : ℕ → ℕ → ℤ := fun i l => (-1 : ℤ) ^ (i - l) * (i.choose l : ℤ)
  refine ⟨fun l => ∑ i ∈ Finset.range N, if l ≤ i then c i l • b i else 0, ?_, ?_, ?_⟩
  · intro l _
    refine Subring.sum_mem _ fun i hi => ?_
    split_ifs
    · exact Subring.zsmul_mem _ (hbA i (Finset.mem_range.mp hi)) _
    · exact Subring.zero_mem _
  · calc x = ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range N,
          if l ≤ i then (1 + π) ^ l * (c i l • b i) else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [pow_eq_sum_one_add_pow_mul_choose π i, Finset.sum_mul,
            sum_range_ite _ (Finset.mem_range.mp hi)]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs
          · rw [zsmul_eq_mul, mul_assoc]
          · rfl
      _ = ∑ l ∈ Finset.range N, ∑ i ∈ Finset.range N,
          if l ≤ i then (1 + π) ^ l * (c i l • b i) else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
  · intro l _
    have hpos : 0 < ‖π‖ ^ (N - 1) := pow_pos hπ0 _
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)) fun i hi => ?_
    have hiN := Finset.mem_range.mp hi
    split_ifs
    · refine (IsUltrametricDist.norm_zsmul_le _ _).trans ?_
      have h1 : ‖π‖ ^ (N - 1) ≤ ‖π‖ ^ i := pow_le_pow_of_le_one hπ0.le hπ1 (by omega)
      have h2 := hb i hiN
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      calc ‖b i‖ * ‖π‖ ^ (N - 1) ≤ ‖b i‖ * ‖π‖ ^ i :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖π‖ ^ i * ‖b i‖ := mul_comm _ _
        _ ≤ ‖x‖ := h2
    · rw [norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)

end AbsoluteGrothendieck
