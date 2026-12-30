import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.ColumnCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding (up_entry up_up up_col col_entry)
open GeneralLinearForms.Proofs₂.MatrixMapContinuity (cont_col cont_up)

variable {n l : ℕ}

variable {F : (Fin l → ℝ) → ℂ} {Φ : GL (Fin n) ℝ → ℂ}

theorem pt_gt (hl : 0 < l) (hm : St_mat) (hΦ : Eqz (l + 1) Φ) (hF : Bump l F) {l' : ℕ} (h1 : l < l') (h2 : l' < n)
    (x' : Fin l' → ℝ) (g : GL (Fin n) ℝ) (x ξ : Fin l → ℝ) (h0 : F ξ ≠ 0) :
    Φ (col l x * (gam n l ξ)⁻¹ * (col l' x' * g)) =
      exp (2 * Real.pi * I * ((lastEntry x' : ℝ) : ℂ)) * Φ (col l x * (gam n l ξ)⁻¹ * g) := by
  have hξ : ξ (la hl) ≠ 0 := by
    have := cl_pos hl ξ
    rwa [cl_eq hl hF h0] at this
  set A := ga hl ξ hξ
  set a' : GL (Fin l') ℝ := col l x * (up h1.le A)⁻¹ with ha'
  have e1 : col l x * (gam n l ξ)⁻¹ = up h2.le a' := by
    rw [ha', map_mul, map_inv, up_col h1 h2.le, up_up, gam_eq hl (h1.le.trans h2.le) ξ hξ]
  have q1 : IsUnipotentFromRow (l' - 1) (col l x : GL (Fin l') ℝ) := fun a b ha _ => by
    rw [col_entry, dif_neg (fun e => by omega), add_zero]
  have q2 : IsUnipotentFromRow (l' - 1) (up h1.le A) := fun a b ha _ => by
    rw [up_entry, dif_neg (fun e => by omega)]
  have q3 : IsUnipotentFromRow (l' - 1) a' := ((hm ℝ l').qs (l' - 1)).2.1 _ _ q1 (((hm ℝ l').qs (l' - 1)).2.2 _ q2)
  have e2 : lastRow₄ a' = lastRow₄ 1 := (((hm ℝ l').z0 a').2.2.2.2.2.1 (by omega)).1 q3
  have c1 := (hm ℝ n).cj l' h2.le a' x'
  have c2 := ((hm ℝ n).cj l' h2.le 1 x').2
  rw [Units.val_one, one_mulVec] at c2
  rw [e1, ← mul_assoc, c1.1, mul_assoc, hΦ l' h1 h2, c1.2, e2, ← c2]

theorem eq_gt (hl : 0 < l) (hm : St_mat) (hΦ : Eqz (l + 1) Φ) (hF : Bump l F) {l' : ℕ} (h1 : l < l') (h2 : l' < n)
    (x' : Fin l' → ℝ) (g : GL (Fin n) ℝ) :
    osc l F Φ (col l' x' * g) = exp (2 * Real.pi * I * ((lastEntry x' : ℝ) : ℂ)) * osc l F Φ g := by
  unfold osc inn
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = exp (2 * Real.pi * I * ((lastEntry x' : ℝ) : ℂ)) * _
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show _ = exp (2 * Real.pi * I * ((lastEntry x' : ℝ) : ℂ)) * _
  by_cases h0 : F ξ = 0
  · simp [h0]
  · beta_reduce
    rw [pt_gt hl hm hΦ hF h1 h2 x' g x ξ h0]; ring

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.St_r1 → InnerIntegralDecay → OscillatoryIntegralModerateGrowth → OscillatoryIntegralEquivariance := by
  intro hm hr _ ho n l r F Φ hl hln hF hΦ hE l' h1 h2 x' g
  rcases h1.eq_or_lt with rfl | h1
  · exact eq_l hl hm hr ho hΦ hln hF x' g
  · exact eq_gt hl hm hE hF h1 h2 x' g

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
