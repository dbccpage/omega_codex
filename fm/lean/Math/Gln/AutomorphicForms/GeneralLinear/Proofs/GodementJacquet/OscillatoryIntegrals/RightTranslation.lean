import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.DiagonalDerivative

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding (up_entry up_up up_col col_entry)
open GeneralLinearForms.Proofs₂.MatrixMapContinuity (cont_col cont_up)

variable {n l : ℕ}

variable {F : (Fin l → ℝ) → ℂ} {Ψ : GL (Fin n) ℝ → ℂ}

theorem apply_la_ne_zero_of_bump_ne_zero (hl : 0 < l) (hF : Bump l F) {ξ : Fin l → ℝ} (h : F ξ ≠ 0) : ((ξ (la hl) : ℝ) : ℂ) ≠ 0 := by
  have := cl_pos hl ξ
  rw [cl_eq hl hF h] at this
  exact_mod_cast this

theorem rwM_apply_la (hl : 0 < l) (ξ : Fin l → ℝ) (b : Fin l) : rwM l l ξ (la hl) b = ξ b := by
  simp [rwM, (val_add_one_eq_iff_eq_la hl (la hl)).2 rfl]

theorem rw_ne (hl : 0 < l) (ξ : Fin l → ℝ) {c : Fin l} (hc : c ≠ la hl) (b : Fin l) : rwM l l ξ c b = if c = b then 1 else 0 := by
  have : ¬ c.val + 1 = l := fun h => hc ((val_add_one_eq_iff_eq_la hl c).1 h)
  simp [rwM, this]

theorem oscillatory_derivative_last_eq (hl : 0 < l) (hm : St_mat) (hr : St_r1) (ho : OscillatoryIntegralModerateGrowth) {r : ℕ} (hΨ : HasUniformModerateGrowth₂ r Ψ) (hln : l < n) (hF : Bump l F) :
    osc l F (wd [(Fin.castLE hln.le (la hl), ⟨l, hln⟩)] Ψ) 1 = 2 * Real.pi * I * osc l F Ψ 1 := by
  have h := key hl hm hr ho hΨ hln (bump_div hl hF) (la hl)
  have e1 : F1 (fun ξ => ((ξ (la hl) : ℝ) : ℂ)⁻¹ * F ξ) (la hl) = fun ξ => (-(2 * Real.pi * I)) * F ξ := by
    funext ξ
    by_cases h0 : F ξ = 0
    · simp [F1, h0]
    · have := apply_la_ne_zero_of_bump_ne_zero hl hF h0
      simp only [F1]; field_simp
  have e2 : RowEntryMultiple (fun ξ => ((ξ (la hl) : ℝ) : ℂ)⁻¹ * F ξ) (la hl) (la hl) = F := by
    funext ξ
    by_cases h0 : F ξ = 0
    · simp [RowEntryMultiple, h0]
    · have := apply_la_ne_zero_of_bump_ne_zero hl hF h0
      simp only [RowEntryMultiple, rwM_apply_la]; field_simp
  have e3 : ∀ c, c ≠ la hl → RowEntryMultiple (fun ξ => ((ξ (la hl) : ℝ) : ℂ)⁻¹ * F ξ) c (la hl) = fun _ => 0 := fun c hc => by
    funext ξ
    simp [RowEntryMultiple, rw_ne hl ξ hc, hc]
  rw [Finset.sum_eq_single (la hl) (fun c _ hc => by rw [e3 c hc, osc_zero_left]) (by simp), e1, e2, osc_const_mul] at h
  linear_combination h

theorem oscillatory_derivative_eq_zero (hl : 0 < l) (hm : St_mat) (hr : St_r1) (ho : OscillatoryIntegralModerateGrowth) {r : ℕ} (hΨ : HasUniformModerateGrowth₂ r Ψ) (hln : l < n) (hF : Bump l F)
    {b : Fin l} (hb : b ≠ la hl) : osc l F (wd [(Fin.castLE hln.le b, ⟨l, hln⟩)] Ψ) 1 = 0 := by
  have h := key hl hm hr ho hΨ hln hF b
  have hF2 : Bump l fun ξ => ((ξ b : ℝ) : ℂ) * F ξ := bump_mul hF (coord_smooth b)
  have e1 : F1 F b = fun ξ => (-(2 * Real.pi * I)) * (((ξ b : ℝ) : ℂ) * F ξ) := by
    funext ξ; simp only [F1]; ring
  have e2 : RowEntryMultiple F (la hl) b = fun ξ => ((ξ b : ℝ) : ℂ) * F ξ := by
    funext ξ; simp only [RowEntryMultiple, rwM_apply_la]
  have e3 : RowEntryMultiple F b b = F := by
    funext ξ; simp [RowEntryMultiple, rw_ne hl ξ hb]
  have e4 : ∀ c, c ≠ la hl ∧ c ≠ b → RowEntryMultiple F c b = fun _ => 0 := fun c hc => by
    funext ξ; simp [RowEntryMultiple, rw_ne hl ξ hc.1, hc.2]
  rw [Finset.sum_eq_add (la hl) b hb.symm (fun c _ hc => by rw [e4 c hc, osc_zero_left]) (by simp) (by simp), e1, e2, e3, osc_const_mul,
    oscillatory_derivative_last_eq hl hm hr ho hΨ hln hF2] at h
  linear_combination h

theorem Iab (hl : 0 < l) (hm : St_mat) (hr : St_r1) (ho : OscillatoryIntegralModerateGrowth) {r : ℕ} (hΨ : HasUniformModerateGrowth₂ r Ψ) (hln : l < n) (hF : Bump l F) (b : Fin l) :
    osc l F (wd [(Fin.castLE hln.le b, ⟨l, hln⟩)] Ψ) 1 = (if b.val + 1 = l then 2 * Real.pi * I else 0) * osc l F Ψ 1 := by
  by_cases hb : b = la hl
  · rw [if_pos ((val_add_one_eq_iff_eq_la hl b).2 hb), hb]; exact oscillatory_derivative_last_eq hl hm hr ho hΨ hln hF
  · rw [if_neg (fun h => hb ((val_add_one_eq_iff_eq_la hl b).1 h)), zero_mul]; exact oscillatory_derivative_eq_zero hl hm hr ho hΨ hln hF hb

theorem sum_col_sub_one_mul_eq_sum (hln : l < n) (w : Fin l → ℝ) (W : Fin n → Fin n → ℂ) :
    ∑ c, ∑ d, ((((col l w : GL (Fin n) ℝ).val - 1) c d : ℝ) : ℂ) * W c d =
      ∑ a : Fin l, ((w a : ℝ) : ℂ) * W (Fin.castLE hln.le a) ⟨l, hln⟩ := by
  rw [GeneralLinearForms.Proofs₂.MatrixBlockEmbedding.sum_castLE hln.le]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (⟨l, hln⟩ : Fin n)]
    · rw [col_sub_one, dif_pos ⟨c.2, rfl⟩]
      rfl
    · intro d _ hd
      rw [col_sub_one, dif_neg (fun e => hd (Fin.ext e.2))]; simp
    · simp
  · intro i hi
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [col_sub_one, dif_neg (fun e => absurd e.1 (not_lt.2 hi))]; simp

theorem osc_right_translate (F : (Fin l → ℝ) → ℂ) (Φ : GL (Fin n) ℝ → ℂ) (h y : GL (Fin n) ℝ) :
    osc l F (fun z => Φ (z * h)) y = osc l F Φ (y * h) := by
  unfold osc inn
  simp only [mul_assoc]

theorem col_zero' : (col l (0 : Fin l → ℝ) : GL (Fin n) ℝ) = 1 := by
  apply Units.ext
  have := col_smul_val (n := n) 0 (0 : Fin l → ℝ)
  rw [zero_smul, zero_smul, add_zero] at this
  exact this

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
