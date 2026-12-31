import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelIntegration.MeasurableEquivalence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [ProperSpace K] {n : ℕ}

def BorelDiagonalWeight (b : Tri n → K) : ℝ≥0∞ := ENNReal.ofReal (∏ i : Fin n, ‖b (dgT i)‖ ^ i.val)

theorem continuous_borelDiagonalWeight : Continuous (BorelDiagonalWeight : (Tri n → K) → ℝ≥0∞) :=
  ENNReal.continuous_ofReal.comp (continuous_finsetProd _ fun _ _ => (continuous_norm.comp (continuous_apply _)).pow _)

theorem measurable_borelDiagonalWeight : Measurable (BorelDiagonalWeight : (Tri n → K) → ℝ≥0∞) := continuous_borelDiagonalWeight.measurable

def Tm (b : Tri n → K) : Mx n K := of.symm (tri b)

theorem continuous_triangularToMatrix : Continuous (Tm : (Tri n → K) → Mx n K) := continuous_tri

theorem continuous_matrix_mul_left_mul_right (u v : Matrix (Fin n) (Fin n) K) : Continuous (fun x : Mx n K => of.symm (u * of x * v)) := by
  show Continuous (fun x : Matrix (Fin n) (Fin n) K => u * x * v)
  exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

variable {u v u' v' : Matrix (Fin n) (Fin n) K} (hu : IsUpperTriangularMatrix₂ u) (hv : IsUpperTriangularMatrix₂ v) (hu' : IsUpperTriangularMatrix₂ u') (hv' : IsUpperTriangularMatrix₂ v')
    (h1 : u' * u = 1) (h2 : u * u' = 1) (h3 : v * v' = 1) (h4 : v' * v = 1)
include hu hv hu' hv' h1 h2 h3 h4

theorem det_ne : (LinearMap.toMatrix' (trG u v)).det ≠ 0 := by
  have hc : (trG u' v').comp (trG u v) = LinearMap.id :=
    LinearMap.ext fun b => (eG hu hv hu' hv' h1 h2 h3 h4).symm_apply_apply b
  have := congrArg Matrix.det (LinearMap.toMatrix'_comp (trG u' v') (trG u v)).symm
  rw [hc, LinearMap.toMatrix'_id, det_one, det_mul] at this
  exact right_ne_zero_of_mul_eq_one this

theorem map_pi_eG_eq_smul (hlin : St_lin) (μ : Measure K) Kp Ts (hL : Lc μ Kp Ts) :
    (Measure.pi fun _ : Tri n => μ).map (eG hu hv hu' hv' h1 h2 h3 h4) =
      ENNReal.ofReal ‖(LinearMap.toMatrix' (trG u v)).det‖⁻¹ • Measure.pi fun _ => μ := by
  have hfun : ⇑(eG hu hv hu' hv' h1 h2 h3 h4) = fun b => LinearMap.toMatrix' (trG u v) *ᵥ b :=
    funext fun b => by show trG u v b = _; exact (LinearMap.toMatrix'_mulVec (trG u v) b).symm
  have h := (hlin K μ Kp Ts hL).1 (Tri n) (LinearMap.toMatrix' (trG u v))
    (by convert det_ne hu hv hu' hv' h1 h2 h3 h4)
  rw [hfun]; convert h

theorem map_withDensity_Fw_trG_eq_smul (hlin : St_lin) (μ : Measure K) Kp Ts (hL : Lc μ Kp Ts) :
    ((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).map (eG hu hv hu' hv' h1 h2 h3 h4) =
      (ENNReal.ofReal ‖(LinearMap.toMatrix' (trG u v)).det‖⁻¹ * ENNReal.ofReal (∏ i : Fin n, ‖u' i i * v' i i‖ ^ i.val)) •
        (Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight := by
  rw [map_wd _ _ measurable_borelDiagonalWeight, map_pi_eG_eq_smul hu hv hu' hv' h1 h2 h3 h4 hlin μ Kp Ts hL, withDensity_smul_measure]
  have : (BorelDiagonalWeight ∘ (eG hu hv hu' hv' h1 h2 h3 h4).symm) =
      ENNReal.ofReal (∏ i : Fin n, ‖u' i i * v' i i‖ ^ i.val) • (BorelDiagonalWeight : (Tri n → K) → ℝ≥0∞) := by
    funext b
    show BorelDiagonalWeight (trG u' v' b) = ENNReal.ofReal _ * BorelDiagonalWeight b
    unfold BorelDiagonalWeight
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => pow_nonneg (norm_nonneg _) _), ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [trG_apply_dgT hu' hv', norm_mul, norm_mul, norm_mul, ← mul_pow]
    ring
  rw [this, withDensity_smul _ measurable_borelDiagonalWeight, smul_smul]

theorem lam_map (hlin : St_lin) (μ : Measure K) Kp Ts (hL : Lc μ Kp Ts) :
    (((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).map Tm).map (fun x : Mx n K => of.symm (u * of x * v)) =
      (ENNReal.ofReal ‖(LinearMap.toMatrix' (trG u v)).det‖⁻¹ * ENNReal.ofReal (∏ i : Fin n, ‖u' i i * v' i i‖ ^ i.val)) •
        ((Measure.pi fun _ : Tri n => μ).withDensity BorelDiagonalWeight).map Tm := by
  rw [Measure.map_map (continuous_matrix_mul_left_mul_right u v).measurable continuous_triangularToMatrix.measurable]
  have : (fun x : Mx n K => of.symm (u * of x * v)) ∘ Tm = Tm ∘ (eG hu hv hu' hv' h1 h2 h3 h4) := by
    funext b
    show of.symm (u * tri b * v) = of.symm (tri (trG u v b))
    rw [tri_trG_eq_mul_tri_mul hu hv]
  rw [this, ← Measure.map_map continuous_triangularToMatrix.measurable (eG hu hv hu' hv' h1 h2 h3 h4).measurable,
    map_withDensity_Fw_trG_eq_smul hu hv hu' hv' h1 h2 h3 h4 hlin μ Kp Ts hL, Measure.map_smul (hf := continuous_triangularToMatrix.measurable.aemeasurable)]
end

end GeneralLinearForms.GodementJacquet.BorelIntegrationFormula
