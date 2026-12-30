import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CompactSupportEntire

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonZetaIntegralBound
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (P P_one md_det_le_factorial_pow_mul_P_pow haar)
open GeneralLinearForms.Proofs₂.GodementJacquetCompactSupport (zeta_integrand_eq_prod_mul_exp measurable_ll)
open GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation (measurable_MM)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι]

theorem mp_bd (σ : ℝ) (hσ : 0 ≤ σ) (z : ℂ) (hz : z.re = σ) (x : Mx n 𝕜) (hx : (of x).det ≠ 0) :
    ‖mp (of x).det z‖ ≤ ((n.factorial : ℝ) ^ dd 𝕜) ^ σ * P x ^ ⌈((n * dd 𝕜 : ℕ) : ℝ) * σ⌉₊ := by
  have hP := P_one x
  have hP0 : 0 < P x := by linarith
  have hm : 0 < md (of x).det := by unfold md; exact pow_pos (norm_pos_iff.2 hx) _
  have e : ‖mp (of x).det z‖ = md (of x).det ^ σ := by
    unfold mp; rw [Complex.norm_exp, Real.rpow_def_of_pos hm]; congr 1; simp [hz]; ring
  rw [e]
  calc md (of x).det ^ σ ≤ ((n.factorial : ℝ) ^ dd 𝕜 * P x ^ (n * dd 𝕜)) ^ σ := Real.rpow_le_rpow hm.le (md_det_le_factorial_pow_mul_P_pow x) hσ
    _ = ((n.factorial : ℝ) ^ dd 𝕜) ^ σ * (P x ^ (n * dd 𝕜)) ^ σ := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.rpow_natCast (P x) (n * dd 𝕜), ← Real.rpow_mul hP0.le, ← Real.rpow_natCast (P x) ⌈_⌉₊]
      exact Real.rpow_le_rpow_of_exponent_le hP (Nat.le_ceil _)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem g_int (μ : Measure 𝕜) [μ.IsAddHaarMeasure] :
    Integrable (fun x : Mx n 𝕜 => (P x ^ (Module.finrank ℝ (Mx n 𝕜) + 1))⁻¹) (muM μ n n) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have := haar (n := n) μ
  have h := integrable_one_add_norm (E := Mx n 𝕜) (μ := muM μ n n) (r := ((Module.finrank ℝ (Mx n 𝕜) + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; rfl

theorem meas (Ψ : ι → Mx n 𝕜 → ℂ) (hΨ : ∀ i, Continuous (Ψ i)) (m : (ι → GL (Fin n) 𝕜) → ℂ) (hm : Continuous m) (s : ℂ) : Measurable (ZIi Ψ m s) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have e : ZIi Ψ m s = fun X => (∏ i, Ψ i (X i)) * GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation.MM m ∅ X * exp ((s - ((n : ℂ) + 1) / 2) * GeneralLinearForms.Proofs₂.GodementJacquetCompactSupport.ll X) := funext (zeta_integrand_eq_prod_mul_exp Ψ m s)
  rw [e]
  exact ((Finset.measurable_prod _ fun i _ => (hΨ i).measurable.comp (measurable_pi_apply i)).mul (measurable_MM m hm ∅)).mul
    (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_ll)))

end GeneralLinearForms.Proofs₂.PoissonZetaIntegralBound
