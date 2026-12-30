import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.SupportNearIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.Decomposition
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffRealPlace
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.ParameterTestIntegral
variable {r : ℕ}

def IwasawaIntegrand (a W' : GL (Fin r) ℝ → ℂ) : ℂ × GL (Fin r) ℝ × (Fin r → Fin 0 → ℝ) → ℂ :=
  fun q => a q.2.1 * W' q.2.1 * mp q.2.1.val.det q.1
def Qh' (a W' : GL (Fin r) ℝ → ℂ) : ℂ × GL (Fin r) ℝ × (Fin r → Fin 0 → ℝ) → ℂ :=
  fun q => a q.2.1 * W' q.2.1 * (Real.log (md q.2.1.val.det) * mp q.2.1.val.det q.1)

theorem Qh_cont {a W' : GL (Fin r) ℝ → ℂ} (ha : Continuous a) (hW : Continuous W') :
    Continuous (IwasawaIntegrand a W') ∧ Continuous (Qh' a W') := by
  have h1 : Continuous fun q : ℂ × GL (Fin r) ℝ × (Fin r → Fin 0 → ℝ) => a q.2.1 * W' q.2.1 :=
    (ha.comp (continuous_fst.comp continuous_snd)).mul (hW.comp (continuous_fst.comp continuous_snd))
  exact ⟨h1.mul mp_cont, h1.mul ((Complex.continuous_ofReal.comp
    (L_cont.comp (continuous_fst.comp continuous_snd))).mul mp_cont)⟩

theorem Qh_der (a W' : GL (Fin r) ℝ → ℂ) (s : ℂ) (x : GL (Fin r) ℝ) (Y : Fin r → Fin 0 → ℝ) :
    HasDerivAt (fun s => IwasawaIntegrand a W' (s, x, Y)) (Qh' a W' (s, x, Y)) s := by
  have h1 := (((hasDerivAt_id s).mul_const ((Real.log (md x.val.det) : ℝ) : ℂ)).cexp).const_mul (a x * W' x)
  have h2 : HasDerivAt (fun s => IwasawaIntegrand a W' (s, x, Y)) _ s := h1
  refine h2.congr_deriv ?_
  simp only [Qh', mp, id, one_mul]; ring

theorem mp_bd {y : ℝ} (h : |Real.log (md y)| ≤ 1) (s : ℂ) : ‖mp y s‖ ≤ Real.exp ‖s‖ := by
  unfold mp
  rw [Complex.norm_exp, Complex.re_mul_ofReal]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  calc |s.re| * |Real.log (md y)| ≤ ‖s‖ * 1 :=
        mul_le_mul (Complex.abs_re_le_norm s) h (abs_nonneg _) (norm_nonneg _)
    _ = ‖s‖ := mul_one _

theorem norm_iwasawaIntegrand_le_exp_mul (a W' : GL (Fin r) ℝ → ℂ)
    (hL : ∀ (t : Fin r → ℝˣ) o, IsUnitaryGL o → a (dg t * o) ≠ 0 → |Real.log (md (dg t * o).val.det)| ≤ 1)
    (s : ℂ) (p : IntegrationDomain ℝ r 0) (ho : IsUnitaryGL p.1.1) : ‖ParametrisedIntegrand (IwasawaIntegrand a W') s p‖ ≤ Real.exp ‖s‖ * ‖ParametrisedIntegrand (IwasawaIntegrand a W') 0 p‖ := by
  simp only [ParametrisedIntegrand, inI]
  split_ifs with h
  · simp only [IwasawaIntegrand]
    by_cases h0 : a (dg (fun i => Units.mk0 _ (h i)) * p.1.1) = 0
    · simp [h0]
    · have h1 := mp_bd (hL _ _ ho h0) s
      have h2 : ∀ y : ℝ, mp y 0 = 1 := fun y => by simp [mp]
      rw [h2, mul_one]
      simp only [norm_mul]
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg (a (dg (fun i => Units.mk0 _ (h i)) * p.1.1)))
        (norm_nonneg (W' (dg (fun i => Units.mk0 _ (h i)) * p.1.1))))
      have h3 := mul_le_mul_of_nonneg_right this (norm_nonneg (∏ i : Fin r, mp (p.1.2 i) (2 * (i.val : ℂ) - r)))
      refine h3.trans (le_of_eq ?_); ring
  · simp

instance pr0 : IsProbabilityMeasure (muM (volume : Measure ℝ) r 0) := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) := by
    rw [Measure.pi_of_empty]; infer_instance
  unfold muM; infer_instance

theorem iwasawaIntegrand_eq_inI (a W' : GL (Fin r) ℝ → ℂ) (s : ℂ) (p : IntegrationDomain ℝ r 0) :
    ParametrisedIntegrand (IwasawaIntegrand a W') s p = inI (fun h => a h * W' h * mp h.val.det s) p.1.1 p.1.2 := rfl

theorem integral_eq_iwasawa_product_integral (ν : Measure (GL (Fin r) ℝ)) [IsProbabilityMeasure ν] (a W' : GL (Fin r) ℝ → ℂ) (s : ℂ)
    (hi : Integrable (ParametrisedIntegrand (IwasawaIntegrand a W') s) ((ν.prod (Measure.pi fun _ : Fin r => (volume : Measure ℝ))).prod (muM volume r 0))) :
    INi volume ν (fun h => a h * W' h * mp h.val.det s) ∧
    UnipotentQuotientIntegral₄ volume ν (fun h => a h * W' h * mp h.val.det s)
      = ∫ p, ParametrisedIntegrand (IwasawaIntegrand a W') s p ∂((ν.prod (Measure.pi fun _ : Fin r => (volume : Measure ℝ))).prod (muM volume r 0)) := by
  have h1 : INi volume ν (fun h => a h * W' h * mp h.val.det s) := by
    obtain ⟨y, hy⟩ := hi.prod_left_ae.exists
    exact hy
  refine ⟨h1, ?_⟩
  unfold UnipotentQuotientIntegral₄
  rw [← integral_prod _ h1]
  simp only [iwasawaIntegrand_eq_inI]
  rw [integral_fun_fst (fun q : GL (Fin r) ℝ × (Fin r → ℝ) => inI (fun h => a h * W' h * mp h.val.det s) q.1 q.2)]
  simp

end GeneralLinearForms.Proofs₂.CutoffRealPlace
