import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.MellinNonvanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.LocalZetaEquation.Integrability

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.LocalZetaEquation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def aE (Ψ : Mx n 𝕜 → ℂ) (e : ℂ) (x : Mx n 𝕜) : ℂ := ex0 (fun y => Ψ y.val * mp (dt y).val e) x

theorem mp_add (t : 𝕜) (a b : ℂ) : mp t (a + b) = mp t a * mp t b := by unfold mp; rw [add_mul, Complex.exp_add]
theorem mp_nat (t : 𝕜) (ht : 0 < md t) (k : ℕ) : mp t k = ((md t : ℝ) : ℂ) ^ k := by
  unfold mp; rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log ht]
theorem mp_real (t : 𝕜) (ht : 0 < md t) (r : ℝ) : mp t (r : ℂ) = ((md t ^ r : ℝ) : ℂ) := by
  unfold mp; rw [Real.rpow_def_of_pos ht, Complex.ofReal_exp]; push_cast; ring_nf
theorem mp_norm (t : 𝕜) (ht : 0 < md t) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := by
  unfold mp; rw [Complex.norm_exp, Real.rpow_def_of_pos ht]; congr 1; simp [mul_comm]
theorem mp_ne (t : 𝕜) (s : ℂ) : mp t s ≠ 0 := Complex.exp_ne_zero _
theorem ch0 (s : ℂ) (t : 𝕜ˣ) : ch (0, s) t = mp t.val s := by unfold ch mp; simp
theorem mp_cont (e : ℂ) : Continuous fun y : GL (Fin n) 𝕜 => mp (dt y).val e := by
  unfold mp
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (cm.log fun x => (m_pos x).ne')))

theorem val_matrix_unit_of_isUnit (x : Mx n 𝕜) (hx : IsUnit (of x)) : (uu x).val = of x := by rw [matrix_unit_eq_unit x hx]; exact IsUnit.unit_spec _
theorem dt_uu_val_eq_det (x : Mx n 𝕜) (hx : IsUnit (of x)) : (dt (uu x)).val = (of x).det := by
  unfold dt; rw [GeneralLinearGroup.val_det_apply, val_matrix_unit_of_isUnit x hx]

theorem aE_eq_mul_det_pow_of_isUnit (Ψ : Mx n 𝕜 → ℂ) (e : ℂ) (x : Mx n 𝕜) (hx : IsUnit (of x)) : aE Ψ e x = Ψ x * mp (of x).det e := by
  unfold aE; rw [extend_zero_eq_ite_isUnit, if_pos hx, dt_uu_val_eq_det x hx, val_matrix_unit_of_isUnit x hx]; rfl

section
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem integrable_aE_of_convergent (Ψ : Mx n 𝕜 → ℂ) (e : ℂ) (h : IGc μ (fun x => Ψ x.val * 1 * mp (dt x).val (e + n))) : Integrable (aE Ψ e) (muM μ n n) := by
  unfold IGc at h
  convert h using 1
  funext x
  unfold aE
  rw [extend_zero_eq_ite_isUnit, extend_zero_eq_ite_isUnit]
  by_cases hx : IsUnit (of x)
  · rw [if_pos hx, if_pos hx, ← dt_uu_val_eq_det x hx, mp_add, mp_nat _ (m_pos _)]
    have : (((md (dt (uu x)).val : ℝ) : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (m_pos _).ne')
    field_simp
  · rw [if_neg hx, if_neg hx, zero_div]

theorem integrable_aE_of_compact_support [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ)) (hΨ : Cpt Ψ) (e : ℂ) : Integrable (aE Ψ e) (muM μ n n) :=
  integrable_aE_of_convergent μ Ψ e (igC μ Ψ hΨ (fun _ => 1) _ continuous_const (mp_cont _) 1 0 (by simp) ((e + n).re) fun x => mp_norm _ (m_pos x) _)

theorem integrable_aE_fourier_of_one_le_re [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ)) (e : ℂ) (he : 1 ≤ e.re) : Integrable (aE (MatrixFourierTransform₂ μ Ψ) e) (muM μ n n) := by
  obtain ⟨Ψ', hΨ'⟩ := fmS μ Ψ
  have : MatrixFourierTransform₂ μ Ψ = Ψ' := funext fun y => (hΨ' y).symm
  rw [this]
  exact integrable_aE_of_convergent μ Ψ' e (igS μ Ψ' (fun _ => 1) _ continuous_const (mp_cont _) 1 0 (by simp) ((e + n).re)
    (by simp; linarith) fun x => mp_norm _ (m_pos x) _)

variable {H : Type} [Group H]

theorem local_zeta_eq_integral_extend_zero (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (Ψ : Mx n 𝕜 → ℂ) (s : ℂ) (g : H) :
    GodementJacquetIntegralLeft μ j w Ψ (0, s) g = ∫ t, aE Ψ (s - ((n : ℂ) + 1) / 2) t * ex0 (fun y => w (g * j y)) t ∂muM μ n n := by
  unfold GodementJacquetIntegralLeft GeneralLinearIntegral
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only []
  unfold aE
  rw [extend_zero_eq_ite_isUnit, extend_zero_eq_ite_isUnit, extend_zero_eq_ite_isUnit]
  by_cases hx : IsUnit (of x)
  · rw [if_pos hx, if_pos hx, if_pos hx, ← dt_uu_val_eq_det x hx, ch0, ← mp_real _ (m_pos _), ← mp_nat _ (m_pos _) n]
    have hr : mp (dt (uu x)).val s * mp (dt (uu x)).val ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) =
        mp (dt (uu x)).val (s - ((n : ℂ) + 1) / 2) * mp (dt (uu x)).val n := by
      rw [← mp_add, ← mp_add]; congr 1; push_cast; ring
    rw [div_eq_iff (mp_ne _ _)]
    linear_combination (Ψ (uu x).val * w (g * j (uu x))) * hr
  · rw [if_neg hx, if_neg hx, if_neg hx]; simp

theorem ZR_eq_integral_aE (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (Ψ : Mx n 𝕜 → ℂ) (s : ℂ) (g : H) :
    GodementJacquetIntegralRight μ j w Ψ (0, s) g = ∫ t, aE Ψ (1 - s - ((n : ℂ) + 1) / 2) t * ex0 (fun y => w (g * j y⁻¹)) t ∂muM μ n n := by
  unfold GodementJacquetIntegralRight GeneralLinearIntegral
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only []
  unfold aE
  rw [extend_zero_eq_ite_isUnit, extend_zero_eq_ite_isUnit, extend_zero_eq_ite_isUnit]
  by_cases hx : IsUnit (of x)
  · rw [if_pos hx, if_pos hx, if_pos hx, ← dt_uu_val_eq_det x hx, ch0, ← mp_real _ (m_pos _), ← mp_nat _ (m_pos _) n]
    have hr : mp (dt (uu x)).val ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) =
        mp (dt (uu x)).val (1 - s - ((n : ℂ) + 1) / 2) * mp (dt (uu x)).val n * mp (dt (uu x)).val s := by
      rw [← mp_add, ← mp_add]; congr 1; push_cast; ring
    rw [hr, div_eq_iff (mp_ne _ _), div_mul_eq_mul_div, div_eq_iff (mp_ne _ _)]
    ring
  · rw [if_neg hx, if_neg hx, if_neg hx]; simp
end

variable {ι : Type} [Fintype ι] [MeasurableSpace 𝕜]

theorem ZIi_eq_FF_empty (Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (aR : ι → Mx n 𝕜 → ℂ) (X : ι → Mx n 𝕜) :
    ZIi Ψ m s X = PlaceByPlaceIntegrand m (fun i => aE (Ψ i) (s - ((n : ℂ) + 1) / 2)) aR ∅ X := by
  unfold ZIi PlaceByPlaceIntegrand MM
  by_cases h : ∀ i, IsUnit (of (X i))
  · rw [dif_pos h, if_pos h]
    simp only [Finset.notMem_empty, if_false]
    have e1 : (fun i => (h i).unit) = fun i => uu (X i) := funext fun i => (matrix_unit_eq_unit _ _).symm
    rw [e1, Finset.prod_congr rfl fun i _ => aE_eq_mul_det_pow_of_isUnit (Ψ i) _ (X i) (h i), Finset.prod_mul_distrib]
    ring
  · rw [dif_neg h, if_neg h]; simp

theorem ZIi_inv_eq_FF_univ (Ψ : ι → Mx n 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (aL : ι → Mx n 𝕜 → ℂ) (X : ι → Mx n 𝕜) :
    ZIi Ψ (fun x => m x⁻¹) (1 - s) X = PlaceByPlaceIntegrand m aL (fun i => aE (Ψ i) (1 - s - ((n : ℂ) + 1) / 2)) Finset.univ X := by
  unfold ZIi PlaceByPlaceIntegrand MM
  by_cases h : ∀ i, IsUnit (of (X i))
  · rw [dif_pos h, if_pos h]
    simp only [Finset.mem_univ, if_true]
    have e1 : (fun i => (h i).unit)⁻¹ = fun i => (uu (X i))⁻¹ := funext fun i => by rw [Pi.inv_apply, matrix_unit_eq_unit _ (h i)]
    rw [e1, Finset.prod_congr rfl fun i _ => aE_eq_mul_det_pow_of_isUnit (Ψ i) _ (X i) (h i), Finset.prod_mul_distrib]
    ring
  · rw [dif_neg h, if_neg h]; simp

end GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
