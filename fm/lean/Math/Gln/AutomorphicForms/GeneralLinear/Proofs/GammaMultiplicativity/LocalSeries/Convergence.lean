import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.CoefficientBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSizeInequality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.TorusLaurentExpansion

theorem ex_abs {m : ℕ} (l : Fin m → ℤ) (N : ℕ) (h : ∀ i, |l i| ≤ N) (j : Fin (m + 1)) : |ex l j| ≤ N := by
  unfold ex
  split_ifs
  · exact h _
  · simp

theorem main : ReductionTheory.ReductionTheoryDef5 → ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → UniformWhittakerSupportBound → St_Lsf := by
  intro _ _ _ hb hc hm hU k _ _ _ u m c ϖ t hc0 _ hϖ ht
  obtain ⟨C, hC⟩ := hU k u (m + 1) c ϖ t hc0 hϖ ht
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = m * C.toNat := ⟨_, rfl⟩
  refine ⟨m * D, fun w w' W1 S1 G1 _ _ G2 => ?_⟩
  obtain ⟨C₁, r₁, g1⟩ := G1
  obtain ⟨C₂, r₂, g2⟩ := G2
  obtain ⟨f, hf⟩ : ∃ f : GL (Fin m) (u.adicCompletion k) → ℂ, f = fun h => w (up m.le_succ h) * w' h * 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (Fin m → ℤ) → ℂ, T = fun l => (q u : ℂ) ^ twoRhoPairing l * mK u fun κ => f (dg (fun j => ϖ ^ l j) * κ) := ⟨_, rfl⟩
  have hLc : ∀ j, Lc u ϖ f j = ∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, T l.1 := by intro j; rw [hT]; rfl
  have supp : ∀ l, T l ≠ 0 → ∀ i, -(D : ℤ) ≤ l i := by
    intro l hl i
    have : ∃ κ ∈ KO u m, f (dg (fun j => ϖ ^ l j) * κ) ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hl
      rw [hT]
      show _ * mK u (fun κ => f (dg (fun j => ϖ ^ l j) * κ)) = 0
      rw [compactMean_eq_zero hc u hn, mul_zero]
    obtain ⟨κ, hκ, hfk⟩ := this
    have hw : w (dg (fun j => ϖ ^ ex l j) * up m.le_succ κ) ≠ 0 := by
      intro e
      apply hfk
      rw [hf]
      show w (up m.le_succ (dg (fun j => ϖ ^ l j) * κ)) * _ * 1 = 0
      rw [map_mul, upperLeftEmbedding_diagonal_zpow hm, e]; simp
    have h1 := exponent_lower_bound m C.toNat (ex l) (by unfold ex; simp)
      (fun i j hij => (neg_le_neg (Int.self_le_toNat C)).trans (hC w W1 S1 (ex l) _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ) hw i j hij)) i.castSucc
    have h2 : ex l i.castSucc = l i := by unfold ex; simp
    rw [h2, ← hD] at h1
    exact h1
  have van : ∀ j : ℤ, j < -((m * D : ℕ) : ℤ) → Lc u ϖ f j = 0 := by
    intro j hj
    rw [hLc]
    refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
    by_contra hl
    have := neg_mul_le_sum_of_neg_le D l.1 (supp l.1 hl)
    rw [l.2] at this
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ m * q u ^ (m * m) * q u ^ r₁ * q u ^ r₂ := ⟨_, rfl⟩
  have q1 := (q_gt u).le
  have q0 : 0 < q u := zero_lt_one.trans (q_gt u)
  have B0 : 0 < B := by rw [hB]; positivity
  have bound : ∀ ν : ℕ, ‖Lc u ϖ f ((ν : ℤ) - (m * D : ℕ))‖ ≤ |C₁| * |C₂| * B ^ D * B ^ ν := by
    intro ν
    rw [hLc]
    have b1 := fs_bound (fun l : {l : Fin m → ℤ // ∑ i, l i = (ν : ℤ) - (m * D : ℕ)} => T l.1)
      ((Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν).subtype _) (fun l hl => ?_)
      (q u ^ (m * m * (ν + D)) * (|C₁| * (q u ^ (ν + D)) ^ r₁ * (|C₂| * (q u ^ (ν + D)) ^ r₂))) (fun l hl => ?_)
    · refine b1.trans ?_
      rw [mul_assoc (|C₁| * |C₂|), ← pow_add, add_comm D ν, hB]
      refine fin_ineq (q u) q1 m r₁ r₂ (ν + D) _ _ (abs_nonneg _) (abs_nonneg _) _ ?_
      rw [Finset.card_subtype, ← box_card]
      exact Finset.card_filter_le _ _
    · rw [Finset.mem_subtype, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      refine ⟨supp l.1 hl i, ?_⟩
      have := upb D l.1 (supp l.1 hl) i
      rw [l.2] at this
      linarith
    · rw [Finset.mem_subtype, Fintype.mem_piFinset] at hl
      have ha : ∀ i, |l.1 i| ≤ ((ν + D : ℕ) : ℤ) := by
        intro i
        have := Finset.mem_Icc.1 (hl i)
        rw [abs_le]; push_cast
        constructor <;> linarith [this.1, this.2, Int.natCast_nonneg ν, Int.natCast_nonneg D]
      rw [hT]
      show ‖(q u : ℂ) ^ twoRhoPairing l.1 * mK u (fun κ => f (dg (fun j => ϖ ^ l.1 j) * κ))‖ ≤ _
      rw [norm_mul]
      refine mul_le_mul ?_ (norm_compactMean_le u _ _ (by positivity) fun κ hκ => ?_) (norm_nonneg _) (by positivity)
      · rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg q0.le, ← zpow_natCast]
        exact zpow_le_zpow_right₀ q1 (rho_le _ _ ha)
      · rw [hf]
        show ‖w (up m.le_succ (dg (fun j => ϖ ^ l.1 j) * κ)) * w' (dg (fun j => ϖ ^ l.1 j) * κ) * 1‖ ≤ _
        rw [mul_one, norm_mul, map_mul, upperLeftEmbedding_diagonal_zpow hm]
        refine mul_le_mul ((g1 _).trans ?_) ((g2 _).trans ?_) (norm_nonneg _) (by positivity)
        · exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (szv_nonneg u _) (localMatrixSize_diagonal_mul_le hb hc u hϖ _ _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ) _ (ex_abs _ _ ha)) _)
            (pow_nonneg (szv_nonneg u _) _) (abs_nonneg _)
        · exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (szv_nonneg u _) (localMatrixSize_diagonal_mul_le hb hc u hϖ _ _ hκ _ ha) _)
            (pow_nonneg (szv_nonneg u _) _) (abs_nonneg _)
  rw [← hf]
  refine ⟨1 / B, by positivity, fun x hx => ⟨geo _ _ B B0 bound x hx, fun hx0 => ?_⟩⟩
  have := shift (Lc u ϖ f) (m * D) van x hx0
  rw [← this, hf]
  rfl

end GeneralLinearForms.Proofs₂.LocalSizeInequality
