import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.NormLowerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

abbrev mu (ν : Measure (GL (Fin (m + 1)) (EE k))) (r : ℕ) : Measure (GL (Fin (m + 1)) (EE k)) :=
  ν.withDensity fun x => ENNReal.ofReal (nm x ^ r)

lemma nm1 (y : GL (Fin (m + 1)) (EE k)) : 1 ≤ nm y := GeneralLinearForms.Proofs₂.ArchimedeanNormLowerBound.one_le_matrixNorm y

lemma one_le_archimedeanNorm_pow (r : ℕ) (y : GL (Fin (m + 1)) (EE k)) : 1 ≤ nm y ^ r := one_le_pow₀ (nm1 y)

lemma continuous_matrixSize₃ : Continuous (nm : GL (Fin (m + 1)) (EE k) → ℝ) := by
  show Continuous fun y : GL (Fin (m + 1)) (EE k) => ‖y.val‖ + ‖y.inv‖
  exact (continuous_norm.comp Units.continuous_val).add (continuous_norm.comp Units.continuous_coe_inv)

lemma dens_meas (r : ℕ) : Measurable fun x : GL (Fin (m + 1)) (EE k) => ENNReal.ofReal (nm x ^ r) :=
  (continuous_matrixSize₃.pow r).measurable.ennreal_ofReal

variable (ν : Measure (GL (Fin (m + 1)) (EE k))) (r : ℕ)

lemma ac2 : ν ≪ mu ν r := by
  refine withDensity_absolutelyContinuous' (dens_meas r).aemeasurable (Eventually.of_forall fun x => ?_)
  have := one_le_archimedeanNorm_pow r x
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  linarith

variable {ν r}

lemma int_iff {f : GL (Fin (m + 1)) (EE k) → ℂ} :
    Integrable f (mu ν r) ↔ Integrable (fun x => (nm x ^ r) • f x) ν := by
  rw [mu, integrable_withDensity_iff_integrable_smul' (dens_meas r) (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine iff_of_eq (congrArg (fun g => Integrable g ν) (funext fun x => ?_))
  rw [ENNReal.toReal_ofReal (by have := one_le_archimedeanNorm_pow r x; linarith)]

lemma norm_eq (f : Lp ℂ 1 (mu ν r)) : ‖f‖ = ∫ x, nm x ^ r * ‖f x‖ ∂ν := by
  rw [L1.norm_eq_integral_norm, integral_withDensity_eq_integral_toReal_smul (dens_meas r)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by have := one_le_archimedeanNorm_pow r x; linarith)]

lemma int_base (f : Lp ℂ 1 (mu ν r)) : Integrable (fun x => nm x ^ r * ‖f x‖) ν := by
  have h := (int_iff.1 (L1.integrable_coeFn f)).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by have := one_le_archimedeanNorm_pow r x; linarith)]

lemma int_W (f : Lp ℂ 1 (mu ν r)) {W : GL (Fin (m + 1)) (EE k) → ℂ} {C : ℝ} (hW : Measurable W)
    (hb : ∀ x, ‖W x‖ ≤ C * nm x ^ r) : Integrable (fun x => W x * f x) ν := by
  refine ((int_base f).const_mul C).mono'
    (hW.aestronglyMeasurable.mul (Lp.stronglyMeasurable f).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

lemma exLam {W : GL (Fin (m + 1)) (EE k) → ℂ} {C : ℝ} (hW : Measurable W)
    (hb : ∀ x, ‖W x‖ ≤ C * nm x ^ r) : ∃ Λ : Lp ℂ 1 (mu ν r) →L[ℂ] ℂ, ∀ f, Λ f = ∫ x, W x * f x ∂ν := by
  let L : Lp ℂ 1 (mu ν r) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, W x * f x ∂ν
      map_add' := fun f g => by
        rw [← integral_add (int_W f hW hb) (int_W g hW hb)]
        refine integral_congr_ae ?_
        filter_upwards [(ac2 ν r) (Lp.coeFn_add f g)] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(ac2 ν r) (Lp.coeFn_smul c f)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
  refine ⟨L.mkContinuous C fun f => ?_, fun f => rfl⟩
  show ‖∫ x, W x * f x ∂ν‖ ≤ C * ‖f‖
  rw [norm_eq, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (int_W f hW hb).norm ((int_base f).const_mul C) fun x => ?_)
  simp only [norm_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

end GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
