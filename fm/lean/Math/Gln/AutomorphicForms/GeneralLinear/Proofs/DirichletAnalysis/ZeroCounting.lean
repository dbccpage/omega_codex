import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletZeroCounting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

theorem divisor_eq_zeroOrder {P : ℂ → ℂ} {U : Set ℂ} (hP : AnalyticOnNhd ℂ P U) (ρ : ℂ) (hρ : ρ ∈ U) :
    MeromorphicOn.divisor P U ρ = (Z P ρ : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hP hρ]
  unfold Z analyticOrderNatAt
  cases analyticOrderAt P ρ <;> simp

theorem sum_zeroOrder_le_finsum_divisor {P : ℂ → ℂ} (c : ℂ) (r : ℝ) (hP : AnalyticOnNhd ℂ P (closedBall c r)) (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, ρ ∈ closedBall c r) :
    (∑ ρ ∈ T, (Z P ρ : ℤ)) ≤ ∑ᶠ u, MeromorphicOn.divisor P (closedBall c r) u := by
  have hfin := (MeromorphicOn.divisor P (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  rw [finsum_eq_sum_of_support_subset _ (s := T ∪ hfin.toFinset)
    (fun u hu => Finset.mem_coe.2 (Finset.mem_union_right _ (hfin.mem_toFinset.2 hu)))]
  calc ∑ ρ ∈ T, (Z P ρ : ℤ) = ∑ ρ ∈ T, MeromorphicOn.divisor P (closedBall c r) ρ :=
        Finset.sum_congr rfl (fun ρ hρ => (divisor_eq_zeroOrder hP ρ (hT ρ hρ)).symm)
    _ ≤ ∑ ρ ∈ T ∪ hfin.toFinset, MeromorphicOn.divisor P (closedBall c r) ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hP i)

theorem main : St_cnt := by
  intro κ hκ
  refine ⟨((3 : ℝ) ^ κ + 1) / Real.log 2, ?_⟩
  intro P c M hM hP hPb hPc r T hr hT
  have hPpos : 0 < ‖P c‖ := lt_of_lt_of_le (Real.exp_pos _) hPc
  have hPc0 : P c ≠ 0 := norm_pos_iff.mp hPpos
  have hr'0 : 0 < r + 1 := by linarith
  have hRabs : |2 * r + 2| = 2 * r + 2 := abs_of_pos (by linarith)
  have hr'abs : |r + 1| = r + 1 := abs_of_pos hr'0
  have hAn : AnalyticOnNhd ℂ P (closedBall c |2 * r + 2|) := fun z _ => hP.analyticAt z
  have hAn' : AnalyticOnNhd ℂ P (closedBall c (r + 1)) := fun z _ => hP.analyticAt z
  have hMt1 : 1 ≤ Real.exp (M * (1 + (2 * r + 2)) ^ κ) :=
    Real.one_le_exp (mul_nonneg hM (Real.rpow_nonneg (by linarith) _))
  have hJ := hAn.sum_divisor_le (r := r + 1) (by rw [hr'abs]; exact hr'0) (by rw [hr'abs, hRabs]; linarith) hMt1 hPc0
    (fun z hz => by
      have hzR : ‖z - c‖ = 2 * r + 2 := by rw [mem_sphere, dist_eq_norm, hRabs] at hz; exact hz
      have h1 := hPb z
      rw [hzR] at h1
      exact h1)
  rw [hr'abs] at hJ
  have hs := sum_zeroOrder_le_finsum_divisor c (r + 1) hAn' T (fun ρ hρ => by
    rw [mem_closedBall, dist_eq_norm]; linarith [hT ρ hρ])
  have hs' : (∑ ρ ∈ T, (Z P ρ : ℝ)) ≤ Real.log (Real.exp (M * (1 + (2 * r + 2)) ^ κ) / ‖P c‖) /
      Real.log ((2 * r + 2) / (r + 1)) := by
    have h1 := (Int.cast_le (R := ℝ)).2 hs
    have e : ((∑ ρ ∈ T, (Z P ρ : ℤ) : ℤ) : ℝ) = ∑ ρ ∈ T, (Z P ρ : ℝ) := by simp [Int.cast_sum]
    rw [e] at h1
    exact le_trans h1 hJ
  have e2 : (2 * r + 2) / (r + 1) = 2 := by rw [div_eq_iff hr'0.ne']; ring
  rw [e2, Real.log_div (Real.exp_pos _).ne' hPpos.ne', Real.log_exp] at hs'
  have hlog : -M ≤ Real.log ‖P c‖ := (Real.le_log_iff_exp_le hPpos).2 hPc
  have h3 : (1 + (2 * r + 2)) ^ κ ≤ (3 : ℝ) ^ κ * (1 + r) ^ κ := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hκ
  have h4 : 1 ≤ (1 + r) ^ κ := Real.one_le_rpow (by linarith) hκ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h5 : M * (1 + (2 * r + 2)) ^ κ - Real.log ‖P c‖ ≤ ((3 : ℝ) ^ κ + 1) * M * (1 + r) ^ κ := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hM, mul_le_mul_of_nonneg_left h4 hM]
  calc (∑ ρ ∈ T, (Z P ρ : ℝ)) ≤ (M * (1 + (2 * r + 2)) ^ κ - Real.log ‖P c‖) / Real.log 2 := hs'
    _ ≤ ((3 : ℝ) ^ κ + 1) * M * (1 + r) ^ κ / Real.log 2 := (div_le_div_iff_of_pos_right hl2).2 h5
    _ = ((3 : ℝ) ^ κ + 1) / Real.log 2 * M * (1 + r) ^ κ := by ring

end GeneralLinearForms.Proofs₂.DirichletZeroCounting
