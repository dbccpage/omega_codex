import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EntireFunctions.MonicPolynomialBound

open Filter Complex Set Metric Topology GeneralLinearForms.DirichletAnalysis
noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireQuotientFiniteOrder

theorem exists_finset_zeros_in_closedBall (D : ℂ → ℂ) (hD : Differentiable ℂ D) (z₀ : ℂ) (h0 : D z₀ ≠ 0) (r : ℝ) :
    ∃ T : Finset ℂ, (∀ ρ ∈ T, ‖ρ - z₀‖ ≤ r) ∧ ∀ w, ‖w - z₀‖ ≤ r → D w = 0 → w ∈ T := by
  classical
  have han : AnalyticOnNhd ℂ D (closedBall z₀ r) := fun z _ => hD.analyticAt z
  have hfin := (MeromorphicOn.divisor D (closedBall z₀ r)).finiteSupport (isCompact_closedBall z₀ r)
  refine ⟨hfin.toFinset.filter (fun ρ => ‖ρ - z₀‖ ≤ r), fun ρ hρ => (Finset.mem_filter.1 hρ).2,
    fun w hw hz => ?_⟩
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
  refine ⟨?_, hw⟩
  rw [GeneralLinearForms.Proofs₂.DirichletZeroCounting.divisor_eq_zeroOrder han w (by simpa [mem_closedBall, dist_eq_norm] using hw)]
  have := GeneralLinearForms.Proofs₂.HadamardFiniteZeroFactorisation.ord_pos hD h0 hz
  simpa [GeneralLinearForms.DirichletAnalysis.Z] using this

theorem key (D E : ℂ → ℂ) (hD : Differentiable ℂ D) (hE : Differentiable ℂ E) (z₀ s₀ : ℂ) (h0 : D z₀ ≠ 0)
    (R K B N : ℝ) (hR : 1 ≤ R) (hs : ‖s₀ - z₀‖ ≤ R) (hK : 0 < K)
    (hDb : ∀ w, ‖w - z₀‖ = 4 * R → ‖D w‖ ≤ ‖D z₀‖ * Real.exp K)
    (hB : ∀ w ∈ sphere s₀ 1, ‖E w * D w‖ ≤ B)
    (hN : ∀ T : Finset ℂ, (∀ ρ ∈ T, ‖ρ - z₀‖ ≤ 2 * R) → ∑ ρ ∈ T, (Z D ρ : ℝ) ≤ N) :
    ‖E s₀‖ * (‖D z₀‖ * Real.exp (-(2 * K))) ≤ B * (2 * R) ^ N := by
  obtain ⟨T, hT1, hT2⟩ := exists_finset_zeros_in_closedBall D hD z₀ h0 (2 * R)
  obtain ⟨g, hg, hDg, hgT⟩ := GeneralLinearForms.Proofs₂.DirichletFactorisation.main D z₀ T hD h0
  have hgne : ∀ w, ‖w - z₀‖ ≤ 2 * R → g w ≠ 0 := by
    intro w hw
    by_cases hwT : w ∈ T
    · exact hgT w hwT
    · have : D w ≠ 0 := fun h => hwT (hT2 w hw h)
      rw [hDg w] at this
      exact left_ne_zero_of_mul this
  set P : ℂ → ℝ := fun w => ∏ ρ ∈ T, ‖w - ρ‖ ^ Z D ρ with hP
  have hP0 : ∀ w, 0 ≤ P w := fun w => Finset.prod_nonneg fun _ _ => by positivity
  have hn : ∀ w, ‖D w‖ = ‖g w‖ * P w := by
    intro w; rw [hDg w, norm_mul, norm_prod]; simp only [norm_pow, hP]
  have hsp : ∀ w ∈ sphere z₀ (4 * R), ‖g w‖ ≤ ‖g z₀‖ * Real.exp K := by
    intro w hw
    have hw1 : ‖w - z₀‖ = 4 * R := by simpa [mem_sphere, dist_eq_norm] using hw
    have hge : ∀ ρ ∈ T, ‖z₀ - ρ‖ ≤ ‖w - ρ‖ := by
      intro ρ hρ
      have h1 := hT1 ρ hρ
      have h2 : ‖w - z₀‖ ≤ ‖w - ρ‖ + ‖ρ - z₀‖ := by
        calc ‖w - z₀‖ = ‖(w - ρ) + (ρ - z₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev z₀ ρ]; linarith
    have hPle : P z₀ ≤ P w := Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun ρ hρ => pow_le_pow_left₀ (norm_nonneg _) (hge ρ hρ) _)
    have hPpos : 0 < P z₀ := by
      have : ‖D z₀‖ ≠ 0 := norm_ne_zero_iff.2 h0
      rw [hn] at this
      exact lt_of_le_of_ne (hP0 _) (Ne.symm (right_ne_zero_of_mul this))
    have e := hDb w hw1
    rw [hn w, hn z₀] at e
    have : ‖g w‖ * P w ≤ (‖g z₀‖ * Real.exp K) * P w := by
      calc _ ≤ ‖g z₀‖ * P z₀ * Real.exp K := e
        _ = (‖g z₀‖ * Real.exp K) * P z₀ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPle (by positivity)
    exact le_of_mul_le_mul_right this (hPpos.trans_le hPle)
  have hlow := low g z₀ (2 * R) K (by linarith) hK hg.differentiableOn
    (fun w hw => hgne w (by rw [mem_ball, dist_eq_norm] at hw; exact hw.le))
    (fun w hw => norm_le_on_closedBall_of_sphere g hg z₀ (4 * R) _ (by linarith) hsp w (by
      rw [mem_ball, dist_eq_norm] at hw; rw [mem_closedBall, dist_eq_norm]; linarith))
    s₀ (by linarith)
  have hbl : ‖E s₀ * g s₀‖ ≤ B := norm_center_le_of_monic_mul_sphere (fun w => E w * g w) (hE.mul hg) s₀ T (Z D) B (fun w hw => by
    have := hB w hw; rwa [hDg w, ← mul_assoc] at this)
  have hPz : P z₀ ≤ (2 * R) ^ N := by
    calc P z₀ ≤ ∏ ρ ∈ T, (2 * R) ^ Z D ρ := Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun ρ hρ => pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact hT1 ρ hρ) _)
      _ = (2 * R) ^ (∑ ρ ∈ T, Z D ρ) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (2 * R) ^ ((∑ ρ ∈ T, Z D ρ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hN T hT1)
  rw [norm_mul] at hbl
  calc ‖E s₀‖ * (‖D z₀‖ * Real.exp (-(2 * K))) = ‖E s₀‖ * (‖g z₀‖ * Real.exp (-(2 * K))) * P z₀ := by
        rw [hn z₀]; ring
    _ ≤ ‖E s₀‖ * ‖g s₀‖ * P z₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)) (hP0 _)
    _ ≤ B * (2 * R) ^ N := mul_le_mul hbl hPz (hP0 _) (le_trans (by positivity) hbl)

theorem absorb (c p y : ℝ) (hc : 1 ≤ c) (hp : 0 ≤ p) (hy : 1 ≤ y) : c * y ^ p ≤ y ^ (p + 1) + c ^ (p + 1) := by
  have hy0 : 0 < y := by linarith
  have hc0 : 0 < c := by linarith
  rcases le_total c y with h | h
  · have : c * y ^ p ≤ y ^ (p + 1) := by
      rw [Real.rpow_add_one hy0.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have : 0 ≤ c ^ (p + 1) := by positivity
    linarith
  · have : c * y ^ p ≤ c ^ (p + 1) := by
      rw [Real.rpow_add_one hc0.ne', mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy0.le h hp) hc0.le
    have : 0 ≤ y ^ (p + 1) := by positivity
    linarith

end GeneralLinearForms.Proofs₂.EntireQuotientFiniteOrder
