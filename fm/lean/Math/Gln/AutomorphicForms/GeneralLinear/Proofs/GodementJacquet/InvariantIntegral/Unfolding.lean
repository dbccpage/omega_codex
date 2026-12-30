import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InvariantIntegral.TriangularElements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.BorelIntegrationFormula GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}

theorem ae_diag (hL : Lc μ Kp Ts) : ∀ᵐ b ∂(Measure.pi fun _ : Tri n => μ), ∀ i, b (dgT i) ≠ 0 := by
  have := hL.haar
  have := nullSingletonClass_of_localData hL
  exact ae_all_iff.2 fun i => Measure.ae_eval_ne (fun _ => μ) (dgT i) 0

theorem measurable_bb : Measurable (bb : (Tri n → K) → GL (Fin n) K) := meas_r.comp continuous_triangularToMatrix.measurable

theorem meas_W : Measurable (W : (Tri n → K) → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp (Continuous.measurable
    (continuous_finsetProd _ fun _ _ => (continuous_norm.comp (continuous_apply _)).pow _)).inv

theorem rinv (hlin : St_lin) (hL : Lc μ Kp Ts) (p : GL (Fin n) K) (h : IsUpperTriangularMatrix₂ p.val) (ψ : GL (Fin n) K → ℝ≥0∞)
    (hψ : Measurable ψ) :
    ∫⁻ b, W b * ψ (bb b * p) ∂(Measure.pi fun _ : Tri n => μ) = ∫⁻ b, W b * ψ (bb b) ∂(Measure.pi fun _ : Tri n => μ) := by
  have hd0 : ENNReal.ofReal ‖(LinearMap.toMatrix' (trG (1 : Matrix (Fin n) (Fin n) K) p.val)).det‖⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (norm_pos_iff.2
      (BorelIntegrationFormula.det_ne isUpperTriangularMatrix_one h isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p h) (mul_one 1) (mul_one 1) p.val_inv p.inv_val)))).ne'
  have h1 : ∫⁻ b, W (eG isUpperTriangularMatrix_one h isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p h) (mul_one 1) (mul_one 1) p.val_inv p.inv_val b) *
      ψ (bb (eG isUpperTriangularMatrix_one h isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p h) (mul_one 1) (mul_one 1) p.val_inv p.inv_val b)) ∂(Measure.pi fun _ : Tri n => μ) =
      ENNReal.ofReal ‖(LinearMap.toMatrix' (trG (1 : Matrix (Fin n) (Fin n) K) p.val)).det‖⁻¹ *
        ∫⁻ b, W b * ψ (bb b) ∂(Measure.pi fun _ : Tri n => μ) := by
    rw [← lintegral_map_equiv (fun b => W b * ψ (bb b)),
      map_pi_eG_eq_smul isUpperTriangularMatrix_one h isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p h) (mul_one 1) (mul_one 1) p.val_inv p.inv_val hlin μ Kp Ts hL,
      lintegral_smul_measure, smul_eq_mul]
  have h2 : ∫⁻ b, W (eG isUpperTriangularMatrix_one h isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p h) (mul_one 1) (mul_one 1) p.val_inv p.inv_val b) *
      ψ (bb (eG isUpperTriangularMatrix_one h isUpperTriangularMatrix_one (isUpperTriangularMatrix_inv p h) (mul_one 1) (mul_one 1) p.val_inv p.inv_val b)) ∂(Measure.pi fun _ : Tri n => μ) =
      ENNReal.ofReal ‖(LinearMap.toMatrix' (trG (1 : Matrix (Fin n) (Fin n) K) p.val)).det‖⁻¹ *
        ∫⁻ b, W b * ψ (bb b * p) ∂(Measure.pi fun _ : Tri n => μ) := by
    have hm : Measurable fun b : Tri n → K => W b * ψ (bb b * p) := meas_W.mul (hψ.comp (measurable_bb.mul_const p))
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr_ae ((ae_diag hL).mono fun b hb => ?_)
    show W (trG 1 p.val b) * ψ (bb (trG 1 p.val b)) = _
    rw [weight_trG_one_eq_inv_norm_det_mul p h, bb_trG_eq_mul p h b hb, mul_assoc]
  exact (ENNReal.mul_right_inj hd0 ENNReal.ofReal_ne_top).1 (h2.symm.trans h1)

theorem meas_map : Measurable (fun x : (Tri n → K) × GL (Fin n) K => of.symm (tri x.1 * x.2.val)) :=
  Measurable.comp (g := fun x : Mx n K × GL (Fin n) K => of.symm (of x.1 * x.2.val))
    (f := fun x : (Tri n → K) × GL (Fin n) K => (Tm x.1, x.2)) measurable_matrix_mul_unit
    ((continuous_triangularToMatrix.measurable.comp measurable_fst).prodMk measurable_snd)

theorem lintegral_unfold_iwasawa (hL : Lc μ Kp Ts) {ν : Measure (GL (Fin n) K)} (hν : IsHaarProbabilityOn (Kp n) ν) (c : ℝ)
    (hc : (((Measure.pi fun _ : Tri n => μ).withDensity fun b =>
      ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)).prod ν).map (fun x => of.symm (tri x.1 * x.2.val)) =
        ENNReal.ofReal c • muM μ n n)
    (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) (F φ : GL (Fin n) K → ℝ≥0∞) (hFm : Measurable F) (hφm : Measurable φ)
    (hF : ∀ (y : GL (Fin n) K) (t : Fin n → Kˣ) (g : GL (Fin n) K), Uni y → F (y * dg t * g) = ENNReal.ofReal (dh t ^ 2) * F g) :
    ENNReal.ofReal c * ∫⁻ h, F h * φ h ∂(G (muM μ n n)) =
      ∫⁻ κ, F κ * ∫⁻ b, W b * φ (bb b * κ) ∂(Measure.pi fun _ : Tri n => μ) ∂ν := by
  have := hL.haar
  have := hν.prob
  have hf : Measurable fun x : Mx n K => δ x * (F (r x) * φ (r x)) :=
    meas_δ.mul ((hFm.comp meas_r).mul (hφm.comp meas_r))
  rw [lint _ hU (fun h => F h * φ h) (hFm.mul hφm)]
  have hfm : Measurable fun a : (Tri n → K) × GL (Fin n) K => δ (of.symm (tri a.1 * a.2.val)) *
      (F (r (of.symm (tri a.1 * a.2.val))) * φ (r (of.symm (tri a.1 * a.2.val)))) := hf.comp meas_map
  have hc' : (((Measure.pi fun _ : Tri n => μ).withDensity BorelIntegrationFormula.BorelDiagonalWeight).prod ν).map
      (fun x => of.symm (tri x.1 * x.2.val)) = ENNReal.ofReal c • muM μ n n := hc
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← hc', lintegral_map hf meas_map,
    lintegral_prod _ hfm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_borelDiagonalWeight hfm.lintegral_prod_right']
  have hst : ∀ᵐ b ∂(Measure.pi fun _ : Tri n => μ), BorelIntegrationFormula.BorelDiagonalWeight b * ∫⁻ κ, δ (of.symm (tri b * κ.val)) *
      (F (r (of.symm (tri b * κ.val))) * φ (r (of.symm (tri b * κ.val)))) ∂ν =
      ∫⁻ κ, W b * (F κ * φ (bb b * κ)) ∂ν := by
    refine (ae_diag hL).mono fun b hb => ?_
    rw [← lintegral_const_mul' _ _ (show BorelIntegrationFormula.BorelDiagonalWeight b ≠ ⊤ from ENNReal.ofReal_ne_top)]
    refine lintegral_congr_ae (hν.ae.mono fun κ hκ => ?_)
    have h1 : of.symm (tri b * κ.val) = e (bb b * κ) := by
      show _ = of.symm ((bb b).val * κ.val)
      rw [bb_val_eq_tri b hb]
    have h2 : δ (of.symm (tri b * κ.val)) = δ (Tm b) := by
      have := δ_mul (Tm b) (e κ)
      have h3 : δ (e κ) = 1 := by
        unfold δ
        have : (of (e κ)).det = κ.val.det := rfl
        rw [this, ((hL.cpt n).2 κ hκ).2.1]; simp
      rw [h3, mul_one] at this
      exact this
    simp only []
    rw [h2, h1, r_e, apply_bb_mul_eq_ofReal_dh_sq_mul hF b hb, ← w_eq b hb]
    ring
  refine (lintegral_congr_ae hst).trans ?_
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun κ => ?_
    have hm : Measurable fun b : Tri n → K => W b * φ (bb b * κ) := meas_W.mul (hφm.comp (measurable_bb.mul_const κ))
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun b => by ring
  · exact ((meas_W.comp measurable_fst).mul ((hFm.comp measurable_snd).mul
      (hφm.comp ((measurable_bb.comp measurable_fst).mul measurable_snd)))).aemeasurable

end GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
