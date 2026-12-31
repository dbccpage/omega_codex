import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.KummerNorms.Norms

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {H : Subgroup (padicInertiaSubgroup p)} {ζ π α : PadicAlgebraicClosure p}

theorem norm_le_uniformizer_pow_succ_of_lt (hU : Unif p H π) {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H) {i : ℕ} (h : ‖x‖ < ‖π‖ ^ i) :
    ‖x‖ ≤ ‖π‖ ^ (i + 1) := by
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  obtain ⟨m, hm⟩ := hU.2.2.2 x hx hx0
  have h0 := hU.2.1
  have h1 := hU.2.2.1
  rw [hm] at h ⊢
  have him : (i : ℤ) < m := by
    rw [← zpow_natCast] at h
    exact (zpow_lt_zpow_iff_right_of_lt_one₀ h0 h1).1 h
  calc ‖π‖ ^ m ≤ ‖π‖ ^ (((i + 1 : ℕ)) : ℤ) :=
        zpow_le_zpow_right_of_le_one₀ h0 h1.le (by push_cast; omega)
    _ = ‖π‖ ^ (i + 1) := zpow_natCast _ _

theorem exists_kummerNorm_approx_of_not_dvd (hRES : ResidueRepresentativesPDivisible p) (hζ : IsPrimitiveRoot ζ p) (hU : Unif p H π)
    (hα : α ^ p = π) {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H) {i : ℕ} (hi : ¬ p ∣ i) (hxn : ‖x‖ = ‖π‖ ^ i) :
    ∃ m, Nrm p H ζ α m ∧ m ∈ InertiaFixedElements₂ p H ∧ ‖m‖ = 1 ∧ ‖1 + x - m‖ < ‖π‖ ^ i := by
  have hπ0 : π ≠ 0 := norm_pos_iff.1 hU.2.1
  have hπi : 0 < ‖π‖ ^ i := pow_pos hU.2.1 i
  have hπi1 : ‖π‖ ^ i < 1 := by
    have : i ≠ 0 := fun h => hi (h ▸ dvd_zero p)
    exact pow_lt_one₀ (norm_nonneg _) hU.2.2.1 this
  have hπK : π ∈ inertiaSubgroupFixedField p H := hU.1
  set y := -x / π ^ i with hy_def
  have hy : ‖y‖ = 1 := by
    rw [hy_def, norm_div, norm_neg, norm_pow, hxn, div_self hπi.ne']
  obtain ⟨z, hzU, hz⟩ := hRES.1 y hy
  obtain ⟨w, hwU, hwz⟩ := hRES.2 z hzU
  have hwK : w ∈ inertiaSubgroupFixedField p H := mem_fixed_field_of_mem_primeToPRootsOfUnity p H hwU
  have hzn : ‖z‖ = 1 := norm_eq_one_of_mem_primeToPRootsOfUnity p hzU
  refine ⟨1 - w ^ p * (α ^ p) ^ i, nrm_lin p hζ (mem_fixed_field_of_mem_primeToPRootsOfUnity p H hwU) hi, ?_, ?_, ?_⟩
  · rw [hα]
    exact (mem_inertiaFixedField_iff p).1 (sub_mem (one_mem _) (mul_mem (pow_mem hwK _) (pow_mem hπK _)))
  · rw [hwz, hα, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;>
      rw [norm_neg, norm_mul, hzn, one_mul, norm_one, norm_pow]
    · exact max_eq_left hπi1.le
    · exact hπi1.ne'
  · rw [hwz, hα]
    have e : 1 + x - (1 - z * π ^ i) = π ^ i * (z - y) := by
      rw [hy_def]
      field_simp
      ring
    rw [e, norm_mul, norm_pow, norm_sub_rev]
    calc ‖π‖ ^ i * ‖y - z‖ < ‖π‖ ^ i * 1 := mul_lt_mul_of_pos_left hz hπi
      _ = ‖π‖ ^ i := mul_one _

theorem exists_kummerNorm_approx_of_prime_mul (hRES : ResidueRepresentativesPDivisible p) (hζ : IsPrimitiveRoot ζ p) (hU : Unif p H π)
    (hα : α ^ p = π) {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H) {k : ℕ} (hk : 1 ≤ k)
    (hxn : ‖x‖ = ‖π‖ ^ (p * k)) (norms_le_uniformBound : ‖ζ - 1‖ ^ p < ‖π‖ ^ (p * k)) :
    ∃ m, Nrm p H ζ α m ∧ m ∈ InertiaFixedElements₂ p H ∧ ‖m‖ = 1 ∧ ‖1 + x - m‖ < ‖π‖ ^ (p * k) := by
  have hp : p.Prime := Fact.out
  have hπ0 : π ≠ 0 := norm_pos_iff.1 hU.2.1
  have hπk : 0 < ‖π‖ ^ k := pow_pos hU.2.1 k
  have hπk1 : ‖π‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg _) hU.2.2.1 (by omega)
  have hπi : 0 < ‖π‖ ^ (p * k) := pow_pos hU.2.1 _
  have hπK : π ∈ inertiaSubgroupFixedField p H := hU.1
  set y := x / π ^ (p * k) with hy_def
  have hy : ‖y‖ = 1 := by
    rw [hy_def, norm_div, norm_pow, hxn, div_self hπi.ne']
  obtain ⟨z, hzU, hz⟩ := hRES.1 y hy
  obtain ⟨w, hwU, hwz⟩ := hRES.2 z hzU
  have hwK : w ∈ inertiaSubgroupFixedField p H := mem_fixed_field_of_mem_primeToPRootsOfUnity p H hwU
  have hwn : ‖w‖ = 1 := norm_eq_one_of_mem_primeToPRootsOfUnity p hwU
  set c := w * π ^ k with hc_def
  have hcK : c ∈ inertiaSubgroupFixedField p H := mul_mem hwK (pow_mem hπK _)
  have hcn : ‖c‖ = ‖π‖ ^ k := by rw [hc_def, norm_mul, hwn, one_mul, norm_pow]
  have h1c : ‖1 + c‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> rw [norm_one, hcn]
    · exact max_eq_left hπk1.le
    · exact hπk1.ne'
  refine ⟨(1 + c) ^ p, kummerNorm_pow_prime p ((mem_inertiaFixedField_iff p).1 (add_mem (one_mem _) hcK)),
    (mem_inertiaFixedField_iff p).1 (pow_mem (add_mem (one_mem _) hcK) _), by rw [norm_pow, h1c, one_pow], ?_⟩
  set S := ∑ j ∈ Finset.Ioo 0 p, c ^ j * 1 ^ (p - j) * ((p.choose j / p : ℕ) : PadicAlgebraicClosure p) with hS_def
  have hexp : (c + 1) ^ p = c ^ p + 1 ^ p + p * S := add_pow_prime_eq' hp c 1
  have hS : ‖S‖ ≤ ‖c‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro j hj
    have hj0 : j ≠ 0 := by
      have := (Finset.mem_Ioo.1 hj).1
      omega
    rw [one_pow, mul_one, norm_mul, norm_pow]
    calc ‖c‖ ^ j * ‖((p.choose j / p : ℕ) : PadicAlgebraicClosure p)‖ ≤ ‖c‖ ^ j * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ‖c‖ := by
          rw [mul_one]
          exact pow_le_of_le_one (norm_nonneg _) (hcn ▸ hπk1.le) hj0
  have hcp : c ^ p = z * π ^ (p * k) := by
    rw [hc_def, mul_pow, hwz, ← pow_mul, mul_comm k p]
  have e : 1 + x - (1 + c) ^ p = π ^ (p * k) * (y - z) - p * S := by
    rw [add_comm 1 c, hexp, hcp, hy_def, one_pow]
    field_simp
    ring
  have hz1 : ‖ζ - 1‖ < ‖π‖ ^ k := by
    refine lt_of_pow_lt_pow_left₀ p hπk.le ?_
    rwa [← pow_mul, mul_comm k p]
  have hD : ‖(p : PadicAlgebraicClosure p) * S‖ < ‖π‖ ^ (p * k) := by
    rw [norm_mul]
    calc ‖(p : PadicAlgebraicClosure p)‖ * ‖S‖ ≤ ‖ζ - 1‖ ^ (p - 1) * ‖π‖ ^ k :=
          mul_le_mul (norm_prime_le_norm_primitiveRoot_sub_one_pow p hζ) (hS.trans hcn.le) (norm_nonneg _)
            (pow_nonneg (norm_nonneg _) _)
      _ < (‖π‖ ^ k) ^ (p - 1) * ‖π‖ ^ k :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hz1 (norm_nonneg _)
            (by have := hp.two_le; omega)) hπk
      _ = ‖π‖ ^ (p * k) := by
          rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, ← pow_mul, mul_comm k p]
  have hA : ‖π ^ (p * k) * (y - z)‖ < ‖π‖ ^ (p * k) := by
    rw [norm_mul, norm_pow]
    calc ‖π‖ ^ (p * k) * ‖y - z‖ < ‖π‖ ^ (p * k) * 1 := mul_lt_mul_of_pos_left hz hπi
      _ = ‖π‖ ^ (p * k) := mul_one _
  rw [e]
  rw [sub_eq_add_neg]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
  rw [norm_neg]
  exact max_lt hA hD

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
