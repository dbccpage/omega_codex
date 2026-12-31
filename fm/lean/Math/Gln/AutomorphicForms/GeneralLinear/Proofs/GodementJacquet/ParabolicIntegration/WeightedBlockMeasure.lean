import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicIntegration.NonzeroMeasure

open Matrix MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  [μ.IsAddHaarMeasure] {i l : ℕ}

theorem measurableSet_det_ne_zero_and_blockTriangular (n : ℕ) : MeasurableSet {x : Mx n K | (of x).det ≠ 0 ∧ BlockTriangular (of x) (βb i n)} := by
  show MeasurableSet ({x : Mx n K | (of x).det ≠ 0} ∩ {x | BlockTriangular (of x) (βb i n)})
  refine MeasurableSet.inter (det_cont.measurable (measurableSet_singleton 0).compl) ?_
  have e : {x : Mx n K | BlockTriangular (of x) (βb i n)} =
      ⋂ r, ⋂ c, {x : Mx n K | βb i n c < βb i n r → x r c = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; exact Iff.rfl
  rw [e]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun c => ?_
  by_cases h : βb i n c < βb i n r
  · simp only [h, true_implies]
    exact (measurable_pi_apply c).comp (measurable_pi_apply r) (measurableSet_singleton 0)
  · simp [h]

theorem lam_ae (hdet : ∀ (a : Fin i → Fin i → K) y (d : Fin l → Fin l → K), (bm a y d).det = (of a).det * (of d).det)
    (hu : ∀ n, ∀ᵐ x ∂muM μ n n, IsUnit (of x)) :
    ∀ᵐ x ∂lam μ i l, ∃ p ∈ BlockParabolicSubgroup₂ K i (i + l), p.val = of x := by
  have h : ∀ᵐ x ∂lam μ i l, (of x).det ≠ 0 ∧ BlockTriangular (of x) (βb i (i + l)) := by
    rw [lam, ae_map_iff Φ_cont.measurable.aemeasurable (measurableSet_det_ne_zero_and_blockTriangular (i + l))]
    haveI : SigmaFinite (muM μ l l) := by unfold muM; infer_instance
    haveI : SigmaFinite (muM μ i l) := by unfold muM; infer_instance
    have h1 : ∀ᵐ t ∂A' μ i l, IsUnit (of t.1) := Measure.quasiMeasurePreserving_fst.ae (hu i)
    have h2 : ∀ᵐ t ∂A' μ i l, IsUnit (of t.2.2) :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        ((withDensity_absolutelyContinuous (muM μ l l) (ρd i)).ae_le (hu l)))
    filter_upwards [h1, h2] with t ht1 ht2
    refine ⟨?_, blockTriangular_bm₂ _ _ _⟩
    show (bm t.1 t.2.1 t.2.2).det ≠ 0
    rw [hdet]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp ht1).ne_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp ht2).ne_zero
  exact h.mono fun x hx => ⟨GeneralLinearGroup.mkOfDetNeZero (of x) hx.1, hx.2, rfl⟩

theorem blocks_of_mem
    (hdet : ∀ (a : Fin i → Fin i → K) y (d : Fin l → Fin l → K), (bm a y d).det = (of a).det * (of d).det)
    (p : GL (Fin (i + l)) K) (hp : p ∈ BlockParabolicSubgroup₂ K i (i + l)) :
    ∃ (ga : GL (Fin i) K) (gd : GL (Fin l) K) (y' : Fin i → Fin l → K), p.val = bm (of.symm ga.val) y' (of.symm gd.val) := by
  have hM := eq_bm_of_blockTriangular _ (mem_blockParabolicSubgroup_iff.mp hp)
  have hne : p.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp p.isUnit).ne_zero
  rw [hM, hdet] at hne
  exact ⟨GeneralLinearGroup.mkOfDetNeZero (of (bA p.val)) (left_ne_zero_of_mul hne),
    GeneralLinearGroup.mkOfDetNeZero (of (bD p.val)) (right_ne_zero_of_mul hne), bY p.val, hM⟩

theorem det_inv_gl {n : ℕ} (g : GL (Fin n) K) : ((g⁻¹ : GL (Fin n) K).val).det = (g.val.det)⁻¹ := by
  have h := congrArg Matrix.det (Units.inv_mul g)
  rw [det_mul, det_one] at h
  exact eq_inv_of_mul_eq_one_left h

theorem cont_lmul {m n k : ℕ} (g : Matrix (Fin m) (Fin n) K) :
    Continuous fun x : Fin n → Fin k → K => of.symm (g * of x) :=
  (Continuous.matrix_mul (continuous_const (y := g)) (continuous_id (X := Matrix (Fin n) (Fin k) K)) :)

theorem cont_rmul {m n k : ℕ} (g : Matrix (Fin n) (Fin k) K) :
    Continuous fun x : Fin m → Fin n → K => of.symm (of x * g) :=
  (Continuous.matrix_mul (continuous_id (X := Matrix (Fin m) (Fin n) K)) (continuous_const (y := g)) :)

theorem ρd_inv (gd : GL (Fin l) K) (x : Fin l → Fin l → K) :
    ρd i (of.symm ((gd⁻¹ : GL (Fin l) K).val * of x)) = ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ i) * ρd i x := by
  simp only [ρd, Equiv.apply_symm_apply, det_mul, norm_mul, mul_pow, det_inv_gl, norm_inv]
  rw [ENNReal.ofReal_mul (by positivity)]

theorem ρd_inv' (gd : GL (Fin l) K) (x : Fin l → Fin l → K) :
    ρd i (of.symm (of x * (gd⁻¹ : GL (Fin l) K).val)) = ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ i) * ρd i x := by
  simp only [ρd, Equiv.apply_symm_apply, det_mul, norm_mul, mul_pow, det_inv_gl, norm_inv]
  rw [mul_comm, ENNReal.ofReal_mul (by positivity)]

theorem map_Dw_mul_left (hl : ∀ (n l : ℕ) (g : GL (Fin n) K), (muM μ n l).map (fun x => of.symm (g.val * of x)) =
      ENNReal.ofReal (‖g.val.det‖⁻¹ ^ l) • muM μ n l) (gd : GL (Fin l) K) :
    (WeightedMatrixMeasure μ i l).map (fun d => of.symm (gd.val * of d)) =
      (ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ l) * ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ i)) • WeightedMatrixMeasure μ i l :=
  map_withDensity_of (muM μ l l) (ρd i) ρd_cont.measurable _ (fun d => of.symm ((gd⁻¹ : GL (Fin l) K).val * of d))
    (cont_lmul _).measurable (cont_lmul _).measurable
    (fun x => by simp [← Matrix.mul_assoc]) _ _ (hl l l gd) (ρd_inv gd)

theorem map_Dw_mul_right (hr : ∀ (n l : ℕ) (g : GL (Fin l) K), (muM μ n l).map (fun x => of.symm (of x * g.val)) =
      ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • muM μ n l) (gd : GL (Fin l) K) :
    (WeightedMatrixMeasure μ i l).map (fun d => of.symm (of d * gd.val)) =
      (ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ l) * ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ i)) • WeightedMatrixMeasure μ i l :=
  map_withDensity_of (muM μ l l) (ρd i) ρd_cont.measurable _ (fun d => of.symm (of d * (gd⁻¹ : GL (Fin l) K).val))
    (cont_rmul _).measurable (cont_rmul _).measurable
    (fun x => by simp [Matrix.mul_assoc]) _ _ (hr l l gd) (ρd_inv' gd)

end GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
