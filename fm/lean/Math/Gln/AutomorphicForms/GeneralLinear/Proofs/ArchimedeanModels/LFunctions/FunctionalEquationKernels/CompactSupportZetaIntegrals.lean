import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.BoundedOnStrips
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Coefficients

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.L_j35 GeneralLinearForms.Proofs₂.GammaFactorGrowth GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_det_unit continuous_modulus₄)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem ch0 (s : ℂ) (t : 𝕜ˣ) : ch (0, s) t = exp (s * Real.log (md t.val)) := by simp [ch]

theorem md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 h) _

def LogModulusDet (X : Mx n 𝕜) : ℝ := Real.log (md (of X).det)

theorem det_cont : Continuous fun X : Mx n 𝕜 => (of X).det :=
  Continuous.matrix_det (continuous_id : Continuous fun X : Matrix (Fin n) (Fin n) 𝕜 => X)

theorem measurable_LD : Measurable (LogModulusDet : Mx n 𝕜 → ℝ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact Real.measurable_log.comp (continuous_modulus₄.comp det_cont).measurable

theorem continuousOn_LD : ContinuousOn (LogModulusDet : Mx n 𝕜 → ℝ) {X | IsUnit (of X)} := by
  refine ContinuousOn.log (continuous_modulus₄.comp det_cont).continuousOn fun X hX => ?_
  exact (md_pos ((Matrix.isUnit_iff_isUnit_det _).1 hX).ne_zero).ne'

theorem boundedOnStrips_IG (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (b : Mx n 𝕜 → ℂ) (hb : Cpt b) (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (c : ℝ) :
    IsEntireBoundedInStrips fun s => GeneralLinearIntegral μ fun y => b y.val * (W y * exp (s * ((c * Real.log (md (dt y).val) : ℝ) : ℂ))) := by
  have e : (fun s : ℂ => GeneralLinearIntegral μ fun y => b y.val * (W y * exp (s * ((c * Real.log (md (dt y).val) : ℝ) : ℂ)))) =
      fun s => ∫ X, (b X * ex0 (fun x => W x * mw x) X) * exp (s * ((c * LogModulusDet X : ℝ) : ℂ)) ∂muM μ n n := by
    funext s
    rw [ig1]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    by_cases h : IsUnit (of X)
    · have hd : (dt h.unit).val = (of X).det := rfl
      simp only [ex0, h, dif_pos, hd, LogModulusDet]; ring
    · simp [ex0, h]
  rw [e]
  obtain ⟨B, hB⟩ := hb.2.1.exists_bound_of_continuousOn (continuousOn_LD.mono hb.2.2)
  refine boundedOnStrips_integral_mul_exp _ _ (int1 μ b hb _ (hW.mul continuous_mw)) _ (measurable_const.mul measurable_LD) (|c| * B) fun X hX => ?_
  have hX' : b X ≠ 0 := fun h => hX (by simp [h])
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB X (subset_tsupport _ hX')) (abs_nonneg _)

theorem continuous_modulus_det_rpow (r : ℝ) : Continuous fun y : GL (Fin n) 𝕜 => ((md (dt y).val ^ r : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((continuous_modulus₄.comp (Units.continuous_val.comp continuous_det_unit)).rpow_const fun x => Or.inl (md_pos (dt x).ne_zero).ne')

theorem boundedOnStrips_ZL (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (b : Mx n 𝕜 → ℂ) (hb : Cpt b) (w : GL (Fin n) 𝕜 → ℂ) (hw : Continuous w) (x₀ : GL (Fin n) 𝕜) :
    IsEntireBoundedInStrips fun s => GodementJacquetIntegralLeft μ (MonoidHom.id _) w b (0, s) x₀ := by
  have := boundedOnStrips_IG μ b hb (fun y => w (x₀ * y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ))
    ((hw.comp (continuous_const.mul continuous_id)).mul (continuous_modulus_det_rpow _)) 1
  convert this using 2 with s
  unfold GodementJacquetIntegralLeft
  congr 1; funext y
  rw [ch0, one_mul]; simp only [MonoidHom.id_apply]; ring

theorem boundedOnStrips_ZR (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (b : Mx n 𝕜 → ℂ) (hb : Cpt b) (w : GL (Fin n) 𝕜 → ℂ) (hw : Continuous w) (x₀ : GL (Fin n) 𝕜) :
    IsEntireBoundedInStrips fun s => GodementJacquetIntegralRight μ (MonoidHom.id _) w b (0, s) x₀ := by
  have := boundedOnStrips_IG μ b hb (fun y => w (x₀ * y⁻¹) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ))
    ((hw.comp (continuous_const.mul continuous_inv)).mul (continuous_modulus_det_rpow _)) (-1)
  convert this using 2 with s
  unfold GodementJacquetIntegralRight
  congr 1; funext y
  rw [ch0, div_eq_mul_inv, ← Complex.exp_neg]; simp only [MonoidHom.id_apply]; push_cast; ring_nf

theorem exists_compactSupport_groupIntegral_ne_zero (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (h1 : W 1 ≠ 0) :
    ∃ β : 𝓢(Mx n 𝕜, ℂ), Cpt β ∧ GeneralLinearIntegral μ (fun y => β y.val * W y) ≠ 0 := by
  have hm1 : (mw (1 : GL (Fin n) 𝕜)) ≠ 0 := by
    have : (of ((1 : GL (Fin n) 𝕜).val : Mx n 𝕜)).det = 1 := Matrix.det_one
    unfold mw
    rw [this]; simp [md]
  obtain ⟨β₀, hs, hc, h0, hI, hu, hV⟩ := bump μ (fun y => W y * mw y) (hW.mul continuous_mw) (mul_ne_zero h1 hm1)
  have hcs : HasCompactSupport fun X => (β₀ X : ℂ) := hc.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  have hsm : ContDiff ℝ ∞ fun X => (β₀ X : ℂ) := Complex.ofRealCLM.contDiff.comp hs
  have hts : tsupport (fun X => (β₀ X : ℂ)) ⊆ tsupport β₀ := closure_mono fun X hX h => hX (by simp [h])
  have hcp : Cpt (fun X => (β₀ X : ℂ)) := ⟨hsm.continuous, hcs, hts.trans hu⟩
  refine ⟨hcs.toSchwartzMap hsm, hcp, ?_⟩
  set V : GL (Fin n) 𝕜 → ℂ := fun y => W y * mw y with hVd
  have e : GeneralLinearIntegral μ (fun y => (hcs.toSchwartzMap hsm) y.val * W y) = ∫ X, (β₀ X : ℂ) * ex0 V X ∂muM μ n n := ig1 μ _ W
  rw [e]
  intro hz
  have hint := int1 μ _ hcp V (hW.mul continuous_mw)
  have h2 : ∫ X, ((β₀ X : ℂ) * ex0 V X / V 1).re ∂muM μ n n = 0 := by
    have : ∫ X, (β₀ X : ℂ) * ex0 V X / V 1 ∂muM μ n n = 0 := by rw [integral_div, hz, zero_div]
    have h3 := integral_re (𝕜 := ℂ) (hint.div_const (V 1))
    rw [this] at h3
    simpa using h3
  have := haar (n := n) μ
  have hβi : Integrable β₀ (muM μ n n) := hs.continuous.integrable_of_hasCompactSupport hc
  have h4 : ∫ X, β₀ X / 2 ∂muM μ n n ≤ ∫ X, ((β₀ X : ℂ) * ex0 V X / V 1).re ∂muM μ n n := by
    refine integral_mono (hβi.div_const 2) (hint.div_const (V 1)).re fun X => ?_
    by_cases hX : β₀ X = 0
    · simp [hX]
    · have hXu : IsUnit (of X) := hu (subset_tsupport _ hX)
      have := (hV hXu.unit hX).1
      have e2 : ex0 V X = V hXu.unit := by simp [ex0, hXu]
      simp only
      rw [e2, mul_div_assoc, Complex.re_ofReal_mul]
      nlinarith [h0 X]
  rw [h2, integral_div] at h4
  linarith

end GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
