import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EntireFunctions.PointwiseBound

open Filter Complex Set Metric Topology GeneralLinearForms.DirichletAnalysis
noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireQuotientFiniteOrder

theorem main : GeneralLinearForms.ArchimedeanConverse.FiniteOrderInStripsOfMulExpType := by
  intro D E hD hE ⟨z₀, h0⟩ ⟨C, hC⟩ ⟨_, hF⟩
  refine ⟨hE, fun A => ?_⟩
  obtain ⟨C₂, ρ, hF⟩ := hF (A + 1)
  obtain ⟨Cc, hcnt⟩ := GeneralLinearForms.Proofs₂.DirichletZeroCounting.main 1 zero_le_one
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max C 1 := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a, a = 1 + ‖z₀‖ := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = C₁ * a + |Real.log ‖D z₀‖| := ⟨_, rfl⟩
  have hCC : C ≤ C₁ := hC₁ ▸ le_max_left _ _
  have hC1 : 1 ≤ C₁ := hC₁ ▸ le_max_right _ _
  have ha : 1 ≤ a := by rw [had]; linarith [norm_nonneg z₀]
  have hM : 0 ≤ M := by rw [hMd]; positivity
  have hDM : ∀ s, ‖D s‖ ≤ Real.exp (M * (1 + ‖s - z₀‖)) := by
    intro s
    have h1 : ‖D s‖ ≤ C₁ * Real.exp (C₁ * ‖s‖) := (hC s).trans (by
      calc C * Real.exp (C * ‖s‖) ≤ C₁ * Real.exp (C * ‖s‖) := mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCC (norm_nonneg _))) (by linarith))
    have h2 : C₁ ≤ Real.exp C₁ := by have := Real.add_one_le_exp C₁; linarith
    have h3 : ‖s‖ ≤ ‖s - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (s - z₀) z₀
    have e1 : C₁ * ‖s‖ ≤ C₁ * (‖s - z₀‖ + ‖z₀‖) := mul_le_mul_of_nonneg_left h3 (by linarith)
    have e2 : 0 ≤ C₁ * (‖s - z₀‖ * ‖z₀‖) := by positivity
    have e3 : 0 ≤ |Real.log ‖D z₀‖| * (1 + ‖s - z₀‖) := by positivity
    have e4 : M * (1 + ‖s - z₀‖) = C₁ + C₁ * (‖s - z₀‖ + ‖z₀‖) + C₁ * (‖s - z₀‖ * ‖z₀‖)
        + |Real.log ‖D z₀‖| * (1 + ‖s - z₀‖) := by rw [hMd, had]; ring
    calc ‖D s‖ ≤ Real.exp C₁ * Real.exp (C₁ * ‖s‖) := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      _ = Real.exp (C₁ + C₁ * ‖s‖) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hDz : Real.exp (-M) ≤ ‖D z₀‖ := by
    have hpos : 0 < ‖D z₀‖ := norm_pos_iff.2 h0
    calc Real.exp (-M) ≤ Real.exp (Real.log ‖D z₀‖) := Real.exp_le_exp.2 (by
          have := neg_abs_le (Real.log ‖D z₀‖)
          have : 0 ≤ C₁ * a := by positivity
          rw [hMd]; linarith)
      _ = _ := Real.exp_log hpos
  have hcnt' := hcnt D z₀ M hM hD (fun s => by rw [Real.rpow_one]; exact hDM s) hDz
  obtain ⟨W, hWd⟩ : ∃ W, W = |Cc| * M := ⟨_, rfl⟩
  have hW : 0 ≤ W := by rw [hWd]; positivity
  obtain ⟨t, htd⟩ : ∃ t, t = (2 : ℝ) ^ (max ρ 0) := ⟨_, rfl⟩
  have ht : 0 ≤ t := by rw [htd]; positivity
  obtain ⟨p, hpd⟩ : ∃ p, p = max ρ 2 := ⟨_, rfl⟩
  have hp2 : 2 ≤ p := hpd ▸ le_max_right _ _
  have hpr : max ρ 0 ≤ p := by rw [hpd]; exact max_le_max le_rfl (by norm_num)
  obtain ⟨c, hcd⟩ : ∃ c, c = t + 6 * W * a ^ 2 + 5 * M + 8 * M * a + 2 := ⟨_, rfl⟩
  have hc : 1 ≤ c := by
    have : 0 ≤ 6 * W * a ^ 2 + 5 * M + 8 * M * a := by positivity
    rw [hcd]; linarith
  refine ⟨|C₂| * Real.exp (c ^ (p + 1)), p + 1, fun s hs => ?_⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = 1 + ‖s‖ := ⟨_, rfl⟩
  have hy : 1 ≤ y := by rw [hyd]; linarith [norm_nonneg s]
  have hy0 : 0 < y := by linarith
  have hRa : a + ‖s‖ ≤ a * y := by rw [hyd]; nlinarith [norm_nonneg s]
  have hsz : ‖s - z₀‖ ≤ a + ‖s‖ := by
    have := norm_sub_le s z₀
    rw [had]; linarith
  have hB : ∀ w ∈ sphere s 1, ‖E w * D w‖ ≤ |C₂| * Real.exp (t * y ^ p) := by
    intro w hw
    have hw1 : ‖w - s‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hw
    have hre : |w.re| ≤ A + 1 := by
      have h1 : w.re = s.re + (w - s).re := by simp
      have h2 := Complex.abs_re_le_norm (w - s)
      rw [h1]
      exact (abs_add_le _ _).trans (by linarith)
    have hwn : ‖w‖ ≤ ‖s‖ + 1 := by
      have : ‖w‖ ≤ ‖w - s‖ + ‖s‖ := by simpa using norm_add_le (w - s) s
      linarith
    have h1w : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
    have hx : (1 + ‖w‖) ^ ρ ≤ t * y ^ p := by
      calc (1 + ‖w‖) ^ ρ ≤ (1 + ‖w‖) ^ (max ρ 0) := Real.rpow_le_rpow_of_exponent_le h1w (le_max_left _ _)
        _ ≤ (2 * y) ^ (max ρ 0) := Real.rpow_le_rpow (by linarith) (by rw [hyd]; linarith [norm_nonneg s]) (le_max_right _ _)
        _ = t * y ^ (max ρ 0) := by rw [Real.mul_rpow (by norm_num) hy0.le, htd]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy hpr) ht
    calc ‖E w * D w‖ ≤ C₂ * Real.exp ((1 + ‖w‖) ^ ρ) := hF w hre
      _ ≤ |C₂| * Real.exp ((1 + ‖w‖) ^ ρ) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx) (abs_nonneg _)
  have hk := key2 D E hD hE z₀ s (a + ‖s‖) M W _ (by linarith [norm_nonneg s]) hsz hM hW (by positivity)
    hDM hDz hB (fun T hT => by
      have := hcnt' (2 * (a + ‖s‖)) T (by positivity) hT
      rw [Real.rpow_one] at this
      refine this.trans ?_
      rw [hWd]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hM) (by positivity))
  have hq : y ^ 2 ≤ y ^ p := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hy hp2
  have hex := expo a M W (a + ‖s‖) y (y ^ p) t ha hM hW (by positivity) hRa hy hq
  rw [← hcd] at hex
  have hab := absorb c p y hc (by linarith) hy
  rw [← hyd]
  calc ‖E s‖ ≤ _ := hk
    _ = |C₂| * Real.exp (t * y ^ p + 2 * (a + ‖s‖) * (W * (1 + 2 * (a + ‖s‖))) + M
          + 2 * (M * (2 + 4 * (a + ‖s‖)) + 1)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ |C₂| * Real.exp (c ^ (p + 1) + y ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (abs_nonneg _)
    _ = _ := by rw [Real.exp_add, mul_assoc]

end GeneralLinearForms.Proofs₂.EntireQuotientFiniteOrder
