import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.DiscGaussNorms

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open Polynomial AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem gauss_recenter {s μ : ℝ} (hs : 0 < s) (hsμ : s ≤ μ) (c c' : K)
    (hcc : ‖c' - c‖ ≤ μ) (P : K[X]) : discGaussNorm c' s P ≤ discGaussNorm c μ P := by
  have hμ : 0 < μ := hs.trans_le hsμ
  set Q := P.comp (X + C c) with hQ
  have hP : P = Q.comp (X - C c) := by
    rw [hQ, comp_assoc]
    simp
  have hsum : P = ∑ n ∈ Finset.range (Q.natDegree + 1), C (Q.coeff n) * (X - C c) ^ n := by
    conv_lhs => rw [hP, Q.as_sum_range_C_mul_X_pow]
    have e : ∀ F : K[X], F.comp (X - C c) = Polynomial.compRingHom (X - C c) F := fun _ => rfl
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← e, mul_comp, C_comp, X_pow_comp]
  have key : discGaussNorm c' s (∑ n ∈ Finset.range (Q.natDegree + 1), C (Q.coeff n) * (X - C c) ^ n)
      ≤ discGaussNorm c μ P := by
    refine discGaussNorm_sum hs c' _ _ (discGaussNorm_nonneg₃ hμ c P) fun n _ => ?_
    rw [discGaussNorm_mul₂ hs, discGaussNorm_C hs, discGaussNorm_pow hs]
    have h1 : discGaussNorm c' s (X - C c) ≤ μ :=
      (discGaussNorm_X_sub hs c' c).trans (max_le hcc hsμ)
    have h2 : ‖Q.coeff n‖ * μ ^ n ≤ discGaussNorm c μ P :=
      Polynomial.le_gaussNorm (NormedField.toAbsoluteValue K) Q hμ.le n
    calc ‖Q.coeff n‖ * discGaussNorm c' s (X - C c) ^ n ≤ ‖Q.coeff n‖ * μ ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (discGaussNorm_nonneg₃ hs c' _) h1 n) (norm_nonneg _)
      _ ≤ discGaussNorm c μ P := h2
  rwa [← hsum] at key

theorem exists_lt_norm_lt_of_isAlgClosed {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ l : K, a < ‖l‖ ∧ ‖l‖ < b := by
  obtain ⟨z, hz⟩ := NormedField.exists_one_lt_norm K
  set q := ‖z‖ with hqdef
  have hq0 : 0 < q := zero_lt_one.trans hz
  have hlim : Filter.Tendsto (fun n : ℕ => (q ^ (1 / ((n : ℝ) + 1))) ^ 2) Filter.atTop
      (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_const_rpow hq0.ne').tendsto.comp h1
    rw [Real.rpow_zero] at h2
    simpa using h2.pow 2
  have hba : 1 < b / a := (one_lt_div ha).2 hab
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hba)).exists
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.succ_pos n)
  have hwn : ‖w‖ = q ^ (1 / ((n : ℝ) + 1)) := by
    have h3 : ‖w‖ ^ (n + 1) = q := by rw [← norm_pow, hw]
    rw [← h3, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  have ht1 : 1 < ‖w‖ := by rw [hwn]; exact Real.one_lt_rpow hz (by positivity)
  have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at ht1; linarith
  have ht2 : ‖w‖ ^ 2 < b / a := by rw [hwn]; exact hn
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow ha ht1
  refine ⟨w ^ (k + 2), ?_, ?_⟩
  · rw [norm_zpow]
    exact lt_of_le_of_lt hk2 (zpow_lt_zpow_right₀ ht1 (by omega))
  · rw [norm_zpow, zpow_add₀ (norm_ne_zero_iff.mpr hw0)]
    have h4 : ‖w‖ ^ (2 : ℤ) = ‖w‖ ^ 2 := by rw [zpow_two, sq]
    rw [h4]
    have h5 : a * ‖w‖ ^ 2 < b := by
      have := mul_lt_mul_of_pos_left ht2 ha
      rwa [mul_div_cancel₀ _ ha.ne'] at this
    calc ‖w‖ ^ k * ‖w‖ ^ 2 < a * ‖w‖ ^ 2 := mul_lt_mul_of_pos_right hk1 (by positivity)
      _ < b := h5

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
