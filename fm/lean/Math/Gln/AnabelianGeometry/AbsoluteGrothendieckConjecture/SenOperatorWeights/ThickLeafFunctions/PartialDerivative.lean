import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem prod_pow_finsupp_single (r : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    ∏ i, r i ^ (Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) i = r j := by
  classical
  rw [Finset.prod_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

theorem pderiv_expSeries [CharZero CC] (j : Fin (m + 1)) (y : Fin (m + 1) → CC) :
    MvPowerSeries.pderiv (R := CC) j (ex y : PS m CC) = MvPowerSeries.C (y j) * ex y := by
  classical
  ext n
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_C_mul, GaussPointLeaf.coeff_expSeries, GaussPointLeaf.coeff_expSeries,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest : ∏ k ∈ Finset.univ.erase j, y k ^ (n + Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) k /
      (((n + Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) k).factorial : CC) =
      ∏ k ∈ Finset.univ.erase j, y k ^ n k / ((n k).factorial : CC) :=
    Finset.prod_congr rfl fun k hk => by simp [Ne.symm (Finset.ne_of_mem_erase hk)]
  rw [hrest]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  rw [Nat.factorial_succ, pow_succ]
  have h1 : ((n j).factorial : CC) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n j : CC) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n j)
  push_cast
  field_simp

theorem Le_pderiv [IsUltrametricDist CC] (hr : ∀ i, 0 ≤ r i) (j : Fin (m + 1)) (hrj : 0 < r j)
    {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : HasGaussNormLe r (MvPowerSeries.pderiv (R := CC) j g) (K / r j) := by
  classical
  set e : Fin (m + 1) →₀ ℕ := Finsupp.single j 1
  have hc : ∀ n, ‖MvPowerSeries.coeff n (MvPowerSeries.pderiv (R := CC) j g)‖ * ∏ i, r i ^ n i ≤
      (‖MvPowerSeries.coeff (n + e) g‖ * ∏ i, r i ^ (n + e) i) / r j := fun n => by
    rw [MvPowerSeries.coeff_pderiv, norm_mul, le_div_iff₀ hrj, prod_pow_multiIndex_add, prod_pow_finsupp_single]
    have h1 : ‖((n j : CC) + 1)‖ ≤ 1 := by
      exact_mod_cast IsUltrametricDist.norm_natCast_le_one CC (n j + 1)
    have h0 := prod_pow_multiIndex_nonneg hr n
    calc ‖MvPowerSeries.coeff (n + e) g‖ * ‖((n j : CC) + 1)‖ * (∏ i, r i ^ n i) * r j
        ≤ ‖MvPowerSeries.coeff (n + e) g‖ * 1 * (∏ i, r i ^ n i) * r j := by gcongr
      _ = _ := by ring
  refine ⟨?_, fun n => (hc n).trans (div_le_div_of_nonneg_right (hg.2 _) hrj.le)⟩
  have h1 := hg.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  simp only [finsupp_prod_pow_eq_prod] at h1 ⊢
  have hinj : Function.Injective fun n : Fin (m + 1) →₀ ℕ => n + e := add_left_injective e
  have h2 := (h1.comp hinj.tendsto_cofinite).div_const (r j)
  rw [zero_div] at h2
  exact squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr n)) hc h2
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
