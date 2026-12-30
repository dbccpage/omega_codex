import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.CellIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem bd_eq (d : ℕ) (σ : ℝ) (t : Fin m → 𝕜ˣ) : bd d σ t = Real.exp (∑ i : Fin m, d * ((m : ℝ) / 2 - i.val - σ) * Real.log ‖(t i).val‖) := by
  rw [bd, Real.exp_sum]; congr 1; ext i
  rw [Real.rpow_def_of_pos (by simp), mul_comm]

theorem tel (t : Fin m → 𝕜ˣ) (s P : ℝ) (hP : 0 ≤ P) (h : ∀ j, s * Real.log ‖(RankinSelbergDefinitions.rt t j).val‖ ≤ P) (i : Fin m) : s * Real.log ‖(t i).val‖ ≤ m * P := by
  have key : ∀ k : ℕ, ∀ i : Fin m, i.val + k + 1 = m → s * Real.log ‖(t i).val‖ ≤ (k + 1) * P := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have := h i
      rw [RankinSelbergDefinitions.rt, dif_neg (by omega)] at this
      simpa using this
    | succ k ih =>
      intro i hi
      have := h i
      have h2 := ih ⟨i.val + 1, by omega⟩ (by simp; omega)
      rw [RankinSelbergDefinitions.rt, dif_pos (by omega)] at this
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv] at this
      rw [Real.log_mul (by simp) (by simp), Real.log_inv] at this
      push_cast; linarith
  have := key (m - 1 - i.val) i (by omega)
  refine this.trans (mul_le_mul_of_nonneg_right ?_ hP)
  exact_mod_cast (by omega : m - 1 - i.val + 1 ≤ m)

theorem sum_mul_add_mul_abs_le (u : Fin m → ℝ) (P M c e β N : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M) (he : 0 ≤ e) (hβ : 0 ≤ β) (h1 : ∀ i, u i ≤ m * P) (h2 : ∀ i, -u i ≤ m * M)
    (h3 : m ^ 2 * (e - c) ≤ β) (h4 : m ^ 2 * (|c| + e) ≤ N) : ∑ i, (c * u i + e * |u i|) ≤ N * P + β * M := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have : ∀ i, c * u i + e * |u i| ≤ (|c| + e) * (m * P) + max (e - c) 0 * (m * M) := fun i => by
    have a1 : 0 ≤ (|c| + e) * (m * P) := by positivity
    have a2 : 0 ≤ max (e - c) 0 * (m * M) := by positivity
    rcases le_total 0 (u i) with h | h
    · rw [abs_of_nonneg h]
      have := mul_le_mul_of_nonneg_left (h1 i) (show 0 ≤ |c| + e by positivity)
      have := mul_le_mul_of_nonneg_right (le_abs_self c) h
      nlinarith
    · rw [abs_of_nonpos h]
      have := mul_le_mul_of_nonneg_left (h2 i) (le_max_right (e - c) 0)
      have := mul_le_mul_of_nonneg_right (le_max_left (e - c) 0) (show 0 ≤ -u i by linarith)
      nlinarith
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : (m : ℝ) ^ 2 * max (e - c) 0 ≤ β := by rcases le_total (e - c) 0 with h | h <;> simp [h, *]
  have := mul_le_mul_of_nonneg_right h4 hP
  have := mul_le_mul_of_nonneg_right h5 hM
  nlinarith

theorem le_mul_exp_sum_log_norm (h0 : 0 < m) (t : Fin m → 𝕜ˣ) (x D σ s e : ℝ) (d N β : ℕ) (hx : 0 ≤ x) (hD : 0 ≤ D) (he : 0 ≤ e)
    (h3 : m ^ 2 * (e - d * (s - σ)) ≤ β) (h4 : m ^ 2 * (|d * (s - σ)| + e) ≤ N)
    (h : ∀ i κ, x * (1 + ‖(RankinSelbergDefinitions.rt t i).val‖) ^ N ≤ D * bd d σ t * min 1 ‖(RankinSelbergDefinitions.rt t κ).val‖ ^ β) :
    x ≤ D * Real.exp (∑ i : Fin m, (d * ((m : ℝ) / 2 - i.val - s) * Real.log ‖(t i).val‖ - e * |Real.log ‖(t i).val‖|)) := by
  have : Nonempty (Fin m) := ⟨⟨0, h0⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖(RankinSelbergDefinitions.rt t i).val‖
  obtain ⟨κ, hκ⟩ := Finite.exists_min fun i => ‖(RankinSelbergDefinitions.rt t i).val‖
  have p : ∀ j, 0 < ‖(RankinSelbergDefinitions.rt t j).val‖ := fun j => by simp
  have p1 : 0 < min 1 ‖(RankinSelbergDefinitions.rt t κ).val‖ := lt_min one_pos (p κ)
  have p2 : 0 < 1 + ‖(RankinSelbergDefinitions.rt t i).val‖ := by positivity
  have hP : 0 ≤ Real.log (1 + ‖(RankinSelbergDefinitions.rt t i).val‖) := Real.log_nonneg (by linarith [p i])
  have hM : 0 ≤ -Real.log (min 1 ‖(RankinSelbergDefinitions.rt t κ).val‖) := neg_nonneg.2 (Real.log_nonpos p1.le (min_le_left _ _))
  have r := sum_mul_add_mul_abs_le (fun i => Real.log ‖(t i).val‖) _ _ (d * (s - σ)) e β N hP hM he (by positivity)
    (fun j => by simpa using tel t 1 _ hP (fun j => by rw [one_mul]; exact Real.log_le_log (p j) (by linarith [hi j])) j)
    (fun j => by simpa using tel t (-1) _ hM (fun j => by
      rw [neg_one_mul, neg_le_neg_iff]; exact Real.log_le_log p1 ((min_le_right _ _).trans (hκ j))) j) h3 h4
  have := h i κ
  rw [← le_div_iff₀ (by positivity)] at this
  refine this.trans ?_
  rw [mul_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [bd_eq, ← Real.exp_log p1, ← Real.exp_log p2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
  have : ∑ i : Fin m, (d * ((m : ℝ) / 2 - i.val - s) * Real.log ‖(t i).val‖ - e * |Real.log ‖(t i).val‖|) =
      ∑ i : Fin m, d * ((m : ℝ) / 2 - i.val - σ) * Real.log ‖(t i).val‖ - ∑ i : Fin m, (d * (s - σ) * Real.log ‖(t i).val‖ + e * |Real.log ‖(t i).val‖|) := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
  rw [this]; linarith

theorem nwb (hm : ReductionTheory.St_mat) (iw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (cof : PoincareParseval.St_cof) (lam : Measure (GL (Fin m) 𝕜)) (hq : UnipotentQuotientMeasureProperties lam) (h0 : 0 < m) (σ s e : ℝ) (N β : ℕ) (he : 0 < e)
    (h3 : m ^ 2 * (e - dd 𝕜 * (s - σ)) ≤ β) (h4 : m ^ 2 * (|dd 𝕜 * (s - σ)| + e) ≤ N) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : GL (Fin m) 𝕜 → ℂ, TyN ek f →
    (∀ (t : Fin m → 𝕜ˣ) (o : GL (Fin m) 𝕜), IsUnitaryGL o → ∀ i κ, ‖f (dg t * o)‖ * (1 + ‖(RankinSelbergDefinitions.rt t i).val‖) ^ N ≤ D * bd (dd 𝕜) σ t * min 1 ‖(RankinSelbergDefinitions.rt t κ).val‖ ^ β) →
    nw lam (fun x => Real.exp ((s - 1 / 2) * x)) f ≤ C := by
  obtain ⟨C, hC, h⟩ := cell hm iw cof lam hq (2 * e) (by positivity)
  refine ⟨C * ENNReal.ofReal (D ^ 2), ENNReal.mul_ne_top hC (by simp), fun f hf hb => h _ _ (fun y g hy => ?_) fun t o ho => ?_⟩
  · simp only [enorm_uni_mul_of_tyN hf y g hy, logDet_mul₃, ld_eq_zero_of_uni hm y hy, zero_add]
  · have := le_mul_exp_sum_log_norm h0 t _ D σ s e _ N β (norm_nonneg _) hD he.le h3 h4 (hb t o ho)
    have e1 : ld o = 0 := by rw [logDet_eq_mul_log_norm_det, ((iw 𝕜 m).2.2.1 o ho).2.1]; simp
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le) 2).trans (le_of_eq ?_))
    rw [mul_assoc, mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, logDet_mul₃, e1, add_zero, ld_dg_eq_mul_sum_log_norm]
    congr 2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; ext i; push_cast; ring

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
