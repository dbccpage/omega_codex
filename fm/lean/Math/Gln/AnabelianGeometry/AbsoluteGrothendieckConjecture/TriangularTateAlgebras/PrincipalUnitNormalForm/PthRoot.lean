import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.BinomialNorms

namespace AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedAlgebra K R]

theorem a_root {p : ℕ} (hp : p.Prime) (hp0 : 0 < ‖(p : K)‖) {w : R}
    (hw : ‖w‖ ^ (p - 1) < ‖(p : K)‖ ^ p) : ∃ y : R, (1 + y) ^ p = 1 + w := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  set ε := ‖((n + 2 : ℕ) : K)‖ with hεdef
  have hε : ∀ j : ℕ, j ≠ 0 → j < n + 2 → ‖((n + 2).choose j : R)‖ ≤ ε :=
    fun j h0 hj => a_norm_choose (K := K) hp h0 hj
  have hε1 : ε ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub] at hw
  set r := ‖w‖ / ε with hrdef
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) hp0.le
  have hrp : r ^ (n + 1) < ε := by
    rw [hrdef, div_pow, div_lt_iff₀ (pow_pos hp0 _), ← pow_succ']
    exact hw
  have hr1 : r < 1 := by
    have := hrp.trans_le hε1
    exact (pow_lt_one_iff_of_nonneg hr0 (by omega)).mp this
  set k := max r (r ^ (n + 1) / ε) with hkdef
  have hk0 : 0 ≤ k := le_max_of_le_left hr0
  have hk1 : k < 1 := max_lt hr1 ((div_lt_one hp0).mpr hrp)
  set T : R → R := fun y => ((n + 2 : ℕ) : K)⁻¹ • (w - ∑ m ∈ Finset.range n,
    y ^ (m + 2) * ((n + 2).choose (m + 2) : R) - y ^ (n + 2)) with hT
  have hlip : ∀ y z : R, ‖y‖ ≤ r → ‖z‖ ≤ r → ‖T y - T z‖ ≤ k * ‖y - z‖ := by
    intro y z hy hz
    have e : T y - T z = ((n + 2 : ℕ) : K)⁻¹ • ((z ^ (n + 2) - y ^ (n + 2)) +
        ∑ m ∈ Finset.range n, (z ^ (m + 2) - y ^ (m + 2)) * ((n + 2).choose (m + 2) : R)) := by
      simp only [hT]
      rw [← smul_sub]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have hzy : ‖z - y‖ = ‖y - z‖ := norm_sub_rev _ _
    have h1 : ‖z ^ (n + 2) - y ^ (n + 2)‖ ≤ ε * k * ‖y - z‖ := by
      refine (a_pow_sub_pow_le hr0 hz hy _).trans ?_
      rw [hzy, show n + 2 - 1 = n + 1 by omega]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc r ^ (n + 1) = ε * (r ^ (n + 1) / ε) := by field_simp
        _ ≤ ε * k := mul_le_mul_of_nonneg_left (le_max_right _ _) hp0.le
    have h2 : ‖∑ m ∈ Finset.range n, (z ^ (m + 2) - y ^ (m + 2)) *
        ((n + 2).choose (m + 2) : R)‖ ≤ ε * k * ‖y - z‖ := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (mul_nonneg hp0.le hk0) (norm_nonneg _)) fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      calc _ ≤ ‖z ^ (m + 2) - y ^ (m + 2)‖ * ‖((n + 2).choose (m + 2) : R)‖ := norm_mul_le _ _
        _ ≤ (r ^ (m + 2 - 1) * ‖z - y‖) * ε := mul_le_mul (a_pow_sub_pow_le hr0 hz hy _)
            (hε _ (by omega) (by omega)) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hr0 _) (norm_nonneg _))
        _ ≤ (r * ‖y - z‖) * ε := by
            rw [hzy]
            gcongr
            exact pow_le_of_le_one hr0 hr1.le (by omega)
        _ ≤ ε * k * ‖y - z‖ := by
            rw [mul_comm, ← mul_assoc]
            gcongr
            exact le_max_left _ _
    rw [e, norm_smul, norm_inv, ← hεdef]
    calc ε⁻¹ * ‖_‖ ≤ ε⁻¹ * (ε * k * ‖y - z‖) := mul_le_mul_of_nonneg_left
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) (inv_nonneg.mpr hp0.le)
      _ = k * ‖y - z‖ := by field_simp
  have hT0 : ‖T 0‖ = r := by
    simp only [hT, ne_eq, add_eq_zero, OfNat.ofNat_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [norm_smul, norm_inv, ← hεdef, hrdef, div_eq_inv_mul]
  have hmaps : ∀ y : R, ‖y‖ ≤ r → ‖T y‖ ≤ r := by
    intro y hy
    have e : T y = T 0 + (T y - T 0) := by abel
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hT0.le ?_)
    refine (hlip y 0 hy (by rw [norm_zero]; exact hr0)).trans ?_
    rw [sub_zero]
    calc k * ‖y‖ ≤ 1 * r := mul_le_mul hk1.le hy (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  set B := Metric.closedBall (0 : R) r
  have hB : ∀ y : R, y ∈ B ↔ ‖y‖ ≤ r := fun y => mem_closedBall_zero_iff
  let F : B → B := fun y => ⟨T y.1, (hB _).mpr (hmaps y.1 ((hB _).mp y.2))⟩
  have : CompleteSpace B := IsClosed.completeSpace_coe (hs := Metric.isClosed_closedBall)
  have hF : ContractingWith ⟨k, hk0⟩ F := by
    refine ⟨hk1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hlip a.1 b.1 ((hB _).mp a.2) ((hB _).mp b.2)
  obtain ⟨y, hy, -, -⟩ := hF.exists_fixedPoint ⟨0, Metric.mem_closedBall_self hr0⟩
    (edist_ne_top _ _)
  have hy' : T y.1 = y.1 := congrArg Subtype.val hy
  refine ⟨y.1, ?_⟩
  have hpn : ((n + 2 : ℕ) : K) ≠ 0 := norm_pos_iff.mp hp0
  have e2 : ((n + 2 : ℕ) : K) • y.1 = w - ∑ m ∈ Finset.range n,
      y.1 ^ (m + 2) * ((n + 2).choose (m + 2) : R) - y.1 ^ (n + 2) := by
    conv_lhs => rw [← hy']
    simp only [hT]
    rw [smul_inv_smul₀ hpn]
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at e2
  rw [a_one_add_pow, e2]
  ring

end

end AbsoluteGrothendieck.UltrametricPolydiscs
