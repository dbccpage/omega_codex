import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.MultipleSeriesRegrouping

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TorusSumRegrouping
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.LocalSizeInequality

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem pz (a : ℝ) (ha : a ≠ 0) {ι : Type} (s : Finset ι) (l : ι → ℤ) : ∏ i ∈ s, a ^ (l i) = a ^ (∑ i ∈ s, l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

theorem zpow_neg_cpow_eq_cpow_neg_zpow (Q : ℝ) (hQ : 0 < Q) (j : ℤ) (z : ℂ) : (((Q ^ (-j) : ℝ)) : ℂ) ^ z = ((Q : ℂ) ^ (-z)) ^ j := by
  have h1 : ((Q ^ (-j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zpow_ne_zero _ hQ.ne')
  have h2 : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hQ.ne'
  rw [← Complex.cpow_mul_int, Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, ← Complex.ofReal_log (zpow_pos hQ _).le,
    ← Complex.ofReal_log hQ.le, Real.log_zpow]
  congr 1
  push_cast
  ring

theorem det_nrm (hb : St_bas) (u : Pl k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (l : Fin m → ℤ) {κ : GL (Fin m) (u.adicCompletion k)} (hκ : κ ∈ KO u m) :
    ‖(GeneralLinearGroup.det ((dg fun j => ϖ ^ l j) * κ)).val‖ = q u ^ (-(∑ i, l i)) := by
  have q0 : q u ≠ 0 := (zero_lt_one.trans (q_gt u)).ne'
  rw [map_mul, Units.val_mul, norm_mul, norm_det_eq_one_of_mem_maximalCompact₆ hb u hκ, mul_one, GeneralLinearGroup.val_det_apply]
  have h1 : (dg fun j => ϖ ^ l j : GL (Fin m) (u.adicCompletion k)).val = diagonal fun i => (ϖ ^ l i : (u.adicCompletion k)ˣ).val := rfl
  rw [h1, det_diagonal, norm_prod, ← Finset.sum_neg_distrib, ← pz _ q0]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb u hϖ, _root_.inv_zpow']

theorem e_ne (u : Pl k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (χ : (Ad k)ˣ →* ℂ) (e : ℂ) (h : IsUnramifiedWithValueAt χ u e) : e ≠ 0 := by
  have h1 := h ϖ 1 hϖ
  rw [zpow_one] at h1
  rw [← h1]
  intro h0
  have h2 := map_mul χ (GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ) : G k 1)) (GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ) : G k 1))⁻¹
  rw [mul_inv_cancel, map_one, h0, zero_mul] at h2
  exact one_ne_zero h2

theorem term (hb : St_bas) (u : Pl k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (w : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ)
    (w' : GL (Fin m) (u.adicCompletion k) → ℂ) (χ : (Ad k)ˣ →* ℂ) (e s : ℂ) (h : IsUnramifiedWithValueAt χ u e) (l : Fin m → ℤ) {κ : GL (Fin m) (u.adicCompletion k)} (hκ : κ ∈ KO u m) :
    lf u w w' (cu χ u) s ((dg fun j => ϖ ^ l j) * κ) =
      w (up m.le_succ ((dg fun j => ϖ ^ l j) * κ)) * w' ((dg fun j => ϖ ^ l j) * κ) * 1 * (e * (q u : ℂ) ^ (-(s - 1 / 2))) ^ (∑ i, l i) := by
  have hn := det_nrm hb u hϖ l hκ
  have hv := (((hb k).nrm u _).2.1 _).2 hn
  unfold lf cu
  rw [h _ _ hv, hn, zpow_neg_cpow_eq_cpow_neg_zpow _ (zero_lt_one.trans (q_gt u)), mul_zpow]
  ring

theorem main : ReductionTheory.ReductionTheoryDef5 → ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → LocalWhittakerSupport → LocalSeriesHolomorphicExtension := by
  intro _ _ _ hb hc hm hU k _ _ _ u m c ϖ t w w' hc0 _ hϖ ht W1 S1 G1 _ _ G2
  obtain ⟨C, hC⟩ := hU k u (m + 1) c ϖ t w hc0 hϖ ht W1 S1
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = m * C.toNat := ⟨_, rfl⟩
  obtain ⟨C₁, r₁, g1⟩ := G1
  obtain ⟨C₂, r₂, g2⟩ := G2
  obtain ⟨f, hf⟩ : ∃ f : GL (Fin m) (u.adicCompletion k) → ℂ, f = fun h => w (up m.le_succ h) * w' h * 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (Fin m → ℤ) → ℂ, T = fun l => (q u : ℂ) ^ twoRhoPairing l * mK u fun κ => f (dg (fun j => ϖ ^ l j) * κ) := ⟨_, rfl⟩
  have hLs : ∀ x, LocalPairPowerSeries u ϖ w w' (fun _ => 1) x = ∑' j : ℤ, (∑ᶠ l : {l : Fin m → ℤ // ∑ i, l i = j}, T l.1) * x ^ j := by
    intro x; rw [hT, hf]; rfl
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
      (fun i j hij => (neg_le_neg (Int.self_le_toNat C)).trans (hC (ex l) _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ) hw i j hij)) i.castSucc
    have h2 : ex l i.castSucc = l i := by unfold ex; simp
    rw [h2, ← hD] at h1
    exact h1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ m * q u ^ (m * m) * q u ^ r₁ * q u ^ r₂ := ⟨_, rfl⟩
  have q1 := (q_gt u).le
  have q0 : 0 < q u := zero_lt_one.trans (q_gt u)
  have B0 : 0 < B := by rw [hB]; positivity
  have b1 : ∀ ν : ℕ, ∀ l ∈ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν, ‖T l‖ ≤ q u ^ (m * m * (ν + D)) * (|C₁| * (q u ^ (ν + D)) ^ r₁ * (|C₂| * (q u ^ (ν + D)) ^ r₂)) := by
    intro ν l hl
    rw [Fintype.mem_piFinset] at hl
    have ha : ∀ i, |l i| ≤ ((ν + D : ℕ) : ℤ) := by
      intro i
      have := Finset.mem_Icc.1 (hl i)
      rw [abs_le]; push_cast
      constructor <;> linarith [this.1, this.2, Int.natCast_nonneg ν, Int.natCast_nonneg D]
    rw [hT]
    show ‖(q u : ℂ) ^ twoRhoPairing l * mK u (fun κ => f (dg (fun j => ϖ ^ l j) * κ))‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul ?_ (norm_compactMean_le u _ _ (by positivity) fun κ hκ => ?_) (norm_nonneg _) (by positivity)
    · rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg q0.le, ← zpow_natCast]
      exact zpow_le_zpow_right₀ q1 (rho_le _ _ ha)
    · rw [hf]
      show ‖w (up m.le_succ (dg (fun j => ϖ ^ l j) * κ)) * w' (dg (fun j => ϖ ^ l j) * κ) * 1‖ ≤ _
      rw [mul_one, norm_mul, map_mul, upperLeftEmbedding_diagonal_zpow hm]
      refine mul_le_mul ((g1 _).trans ?_) ((g2 _).trans ?_) (norm_nonneg _) (by positivity)
      · exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (szv_nonneg u _) (localMatrixSize_diagonal_mul_le hb hc u hϖ _ _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ) _ (ex_abs _ _ ha)) _)
          (pow_nonneg (szv_nonneg u _) _) (abs_nonneg _)
      · exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (szv_nonneg u _) (localMatrixSize_diagonal_mul_le hb hc u hϖ _ _ hκ _ ha) _)
          (pow_nonneg (szv_nonneg u _) _) (abs_nonneg _)
  have b2 : ∀ ν : ℕ, (((ν + D + 1) ^ m : ℕ) : ℝ) * (q u ^ (m * m * (ν + D)) * (|C₁| * (q u ^ (ν + D)) ^ r₁ * (|C₂| * (q u ^ (ν + D)) ^ r₂))) ≤ |C₁| * |C₂| * B ^ D * B ^ ν := by
    intro ν
    rw [mul_assoc (|C₁| * |C₂|), ← pow_add, add_comm D ν, hB]
    exact fin_ineq (q u) q1 m r₁ r₂ (ν + D) _ _ (abs_nonneg _) (abs_nonneg _) _ le_rfl

  obtain ⟨F, F1, F2, F3⟩ := pure_main T D (|C₁| * |C₂| * B ^ D) B B0 (fun ν => q u ^ (m * m * (ν + D)) * (|C₁| * (q u ^ (ν + D)) ^ r₁ * (|C₂| * (q u ^ (ν + D)) ^ r₂))) (fun ν => by positivity) supp b1 b2
  refine ⟨m * D, 1 / (2 * B), F, by positivity, F1, fun x hx0 hx => by rw [hLs]; exact F2 x hx0 hx, fun χ e s he hx => ?_⟩
  have hx0 : e * (q u : ℂ) ^ (-(s - 1 / 2)) ≠ 0 := by
    refine mul_ne_zero (e_ne u hϖ χ e he) ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 q0.ne')]
    exact Complex.exp_ne_zero _
  rw [hLs, ← F3 _ hx0 hx]
  unfold LocalTorusSeries
  refine tsum_congr fun l => ?_
  rw [compactMean_congr hc u fun κ hκ => term hb u hϖ w w' χ e s he l hκ, compactMean_mul_const, hT, hf, mul_assoc]

end GeneralLinearForms.Proofs₂.TorusSumRegrouping
