import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.GaugeEstimate
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.GodementJacquet.AdelicHeight

theorem tb {m : ℕ} (f : Fin m → ℝ) (μ : ℝ) (μ1 : 1 ≤ μ) (h : ∀ i : Fin m, f i ≤ μ * (if h : i.val + 1 < m then f ⟨i.val + 1, h⟩ else 1)) (i : Fin m) :
    f i ≤ μ ^ m := by
  have : ∀ d, ∀ i : Fin m, m - i.val ≤ d → f i ≤ μ ^ d := fun d => by
    induction d with
    | zero => intro i hi; have := i.2; omega
    | succ d ih =>
      intro i hi
      refine (h i).trans ?_
      rw [pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      split_ifs with e
      · exact ih _ (by simp only; omega)
      · exact one_le_pow₀ μ1
  exact this m i (by omega)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem loc (v : Pl k) (M₀ : (Ad k)ˣ) (iM : IsIntegralAdele₂ M₀.val) (t : Fin m → (Ad k)ˣ) (I : ∀ i, IsIntegralAdele₂ (M₀.val * (rt t i).val)) :
    ‖pv v (M₀ ^ (m * m)).val‖ * ∏ i, ‖pv v (t i).val‖ ≤ 1 := by
  have e1 := TestFunctionGauge.norm_localPart_inv_mul_norm M₀ v
  have μ1 : 1 ≤ ‖pv v (M₀⁻¹).val‖ := by
    rw [← e1]; exact mul_le_of_le_one_right (norm_nonneg _) (iM v)
  have h : ∀ i, ‖pv v (t i).val‖ ≤ ‖pv v (M₀⁻¹).val‖ ^ m := tb (fun i => ‖pv v (t i).val‖) _ μ1 fun i => by
    have := I i v
    rw [rt, Units.val_mul, map_mul, map_mul, norm_mul, norm_mul] at this
    have key : ∀ z : (Ad k)ˣ, ‖pv v M₀.val‖ * (‖pv v (t i).val‖ * ‖pv v (z⁻¹).val‖) ≤ 1 → ‖pv v (t i).val‖ ≤ ‖pv v (M₀⁻¹).val‖ * ‖pv v z.val‖ := fun z hz => by
      have e2 := TestFunctionGauge.norm_localPart_inv_mul_norm z v
      calc ‖pv v (t i).val‖ = ‖pv v (M₀⁻¹).val‖ * ‖pv v z.val‖ * (‖pv v M₀.val‖ * (‖pv v (t i).val‖ * ‖pv v (z⁻¹).val‖)) := by
            linear_combination (-‖pv v (t i).val‖ * (‖pv v (z⁻¹).val‖ * ‖pv v z.val‖)) * e1 - ‖pv v (t i).val‖ * e2
        _ ≤ ‖pv v (M₀⁻¹).val‖ * ‖pv v z.val‖ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = _ := mul_one _
    have := key _ this
    split_ifs at this ⊢ with e
    · exact this
    · simpa using this
  calc _ ≤ ‖pv v (M₀ ^ (m * m)).val‖ * ∏ _i : Fin m, ‖pv v (M₀⁻¹).val‖ ^ m :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i) (norm_nonneg _)
    _ = (‖pv v (M₀⁻¹).val‖ * ‖pv v M₀.val‖) ^ (m * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Units.val_pow_eq_pow_val, map_pow, norm_pow, mul_pow, mul_comm]
    _ = 1 := by rw [e1, one_pow]

theorem logDet_partAway_bddAbove (A : AdeleComponentProperties k) (hc' : AdelicGLComponentProperties k m) (L : IdeleLogNormProperties k) (M' : MatApi (Ad k) m) (S : Finset (Pl k)) (M₀ : (Ad k)ˣ) (iM : IsIntegralAdele₂ M₀.val) :
    ∃ b : ℝ, ∀ (y κ hO : G k m) t, Uni y → (∀ v, gv v κ ∈ KO v m) → IsPartAwayFromPlaces S (y * dg t * κ) hO → (∀ i, IsIntegralAdele₂ (M₀.val * (rt t i).val)) → lnd hO ≤ b := by
  refine ⟨Module.finrank ℚ k * Real.log ‖pinf (M₀ ^ (m * m)).val‖ - ln (M₀ ^ (m * m)), fun y κ hO t hy hκ op I => ?_⟩
  have := L.le (M₀ ^ (m * m) * GeneralLinearGroup.det hO) ‖pinf (M₀ ^ (m * m)).val‖ ⟨?_, fun v => ?_⟩
  · rw [L.mul] at this
    show ln _ ≤ _
    linarith
  · rw [Units.val_mul, map_mul, map_det pinf hO, show GeneralLinearGroup.map pinf hO = 1 from op.1]
    simp
  · rw [Units.val_mul, map_mul, norm_mul, map_det (pv v) hO, show GeneralLinearGroup.map (pv v) hO = _ from op.2 v]
    split_ifs with hv
    · rw [Units.val_one, Matrix.det_one, norm_one, mul_one, Units.val_pow_eq_pow_val, map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (iM v)
    · refine le_trans (le_of_eq ?_) (loc v M₀ iM t I)
      congr 1
      rw [show (gv v (y * dg t * κ)).val.det = pv v (GeneralLinearGroup.det (y * dg t * κ)).val from (map_det (pv v) _).symm, map_mul, map_mul,
        (M'.z0 y).2.2.2.2.2.2 hy, M'.dg.2.1, one_mul, Units.val_mul, map_mul, norm_mul, map_det (pv v) κ,
        show ‖(GeneralLinearGroup.map (pv v) κ).val.det‖ = 1 from EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ A v _ (hκ v), mul_one, Units.coe_prod, map_prod, norm_prod]

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
