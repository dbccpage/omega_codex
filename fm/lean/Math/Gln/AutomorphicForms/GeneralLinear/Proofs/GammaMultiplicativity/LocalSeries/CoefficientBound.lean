import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.LaurentShift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSizeInequality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem norm_compactMean_le [AdeleTopologyProperties k] (u : Pl k) (g : GL (Fin m) (u.adicCompletion k) → ℂ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ κ ∈ KO u m, ‖g κ‖ ≤ M) : ‖mK u g‖ ≤ M := by
  unfold mK
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  by_cases h0 : ((Measure.haar : Measure (G k m)) (B0 k m)).toReal = 0
  · rw [h0, div_zero]; exact hM
  · have hfin : (Measure.haar : Measure (G k m)) (B0 k m) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun e => h0 ?_
      rw [e]; rfl
    have := norm_setIntegral_le_of_norm_le_const (μ := (Measure.haar : Measure (G k m))) (f := fun y => g (gv u y)) hfin fun y hy => h _ (hy.2 u)
    rw [div_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))]
    exact this

theorem zl (hb : St_bas) (u : Pl k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (z : ℤ) (N : ℕ) (h : |z| ≤ N) : ‖(ϖ ^ z : (u.adicCompletion k)ˣ).val‖ ≤ q u ^ N := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb u hϖ, _root_.inv_zpow', ← zpow_natCast]
  exact zpow_le_zpow_right₀ (q_gt u).le (by have := (abs_le.1 h).1; linarith)

theorem localMatrixSize_diagonal_mul_le (hb : St_bas) (hc : St_cmp) (u : Pl k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (l : Fin n → ℤ) (κ) (hκ : κ ∈ KO u n) (N : ℕ)
    (h : ∀ i, |l i| ≤ N) : localMatrixSize u ((dg fun j => ϖ ^ l j) * κ) ≤ q u ^ N := by
  have q1 : 1 ≤ q u ^ N := one_le_pow₀ (q_gt u).le
  have q0 : 0 ≤ q u ^ N := zero_le_one.trans q1
  have hk := ((hc k n).ko u κ).1 hκ
  unfold localMatrixSize
  refine max_le q1 (max_le ((pi_norm_le_iff_of_nonneg q0).2 fun p => ?_) ((pi_norm_le_iff_of_nonneg q0).2 fun p => ?_))
  · have e : ((dg fun j => ϖ ^ l j) * κ : GL (Fin n) (u.adicCompletion k)).val p.1 p.2 = (ϖ ^ l p.1 : (u.adicCompletion k)ˣ).val * κ.val p.1 p.2 := by
      show ((diagonal fun i => ((ϖ ^ l i : (u.adicCompletion k)ˣ) : u.adicCompletion k)) * κ.val) p.1 p.2 = _
      rw [diagonal_mul]
    rw [e, norm_mul]
    exact (mul_le_mul (zl hb u hϖ _ N (h _)) (hk _ _).1 (norm_nonneg _) q0).trans (by rw [mul_one])
  · have e : ((dg fun j => ϖ ^ l j) * κ : GL (Fin n) (u.adicCompletion k)).inv p.1 p.2 = κ.inv p.1 p.2 * (ϖ ^ (-l p.2) : (u.adicCompletion k)ˣ).val := by
      show (κ.inv * (diagonal fun i => (((ϖ ^ l i)⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k))) p.1 p.2 = _
      rw [mul_diagonal, _root_.zpow_neg]
    rw [e, norm_mul]
    exact (mul_le_mul (hk _ _).2 (zl hb u hϖ _ N (by rw [abs_neg]; exact h _)) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem fin_ineq (q : ℝ) (hq : 1 ≤ q) (m r₁ r₂ N : ℕ) (c₁ c₂ : ℝ) (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (card : ℕ) (hcard : card ≤ (N + 1) ^ m) :
    (card : ℝ) * (q ^ (m * m * N) * (c₁ * (q ^ N) ^ r₁ * (c₂ * (q ^ N) ^ r₂))) ≤ c₁ * c₂ * (2 ^ m * q ^ (m * m) * q ^ r₁ * q ^ r₂) ^ N := by
  have e : c₁ * c₂ * (2 ^ m * q ^ (m * m) * q ^ r₁ * q ^ r₂) ^ N = ((2 : ℝ) ^ N) ^ m * (q ^ (m * m * N) * (c₁ * (q ^ N) ^ r₁ * (c₂ * (q ^ N) ^ r₂))) := by ring
  rw [e]
  have q0 : 0 ≤ q := zero_le_one.trans hq
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h3 : (N + 1) ^ m ≤ (2 ^ N) ^ m := Nat.pow_le_pow_left (Nat.lt_two_pow_self) m
  exact_mod_cast hcard.trans h3

end GeneralLinearForms.Proofs₂.LocalSizeInequality
