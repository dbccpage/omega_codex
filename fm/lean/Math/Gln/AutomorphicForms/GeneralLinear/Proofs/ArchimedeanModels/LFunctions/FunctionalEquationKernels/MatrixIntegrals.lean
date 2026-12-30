import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.CompactSupportZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.LocalZetaEquation.KernelFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.Units

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.LocalZetaEquation
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_det_unit continuous_modulus₄)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

def lD (X : Mx n 𝕜) : 𝕜ˣ := dl (fun X : Mx n 𝕜 => (of X).det) X
def HaarDensityExtension (P : GL (Fin n) 𝕜 → ℂ) (X : Mx n 𝕜) : ℂ := ex0 P X / md (of X).det ^ n

theorem measurable_lD : Measurable (lD : Mx n 𝕜 → 𝕜ˣ) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have := GeneralLinearForms.Proofs₂.UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  exact measurable_unitLift _ det_cont.measurable

theorem UU_mul_comp_dt (P : GL (Fin n) 𝕜 → ℂ) (g : 𝕜ˣ → ℂ) (X : Mx n 𝕜) : HaarDensityExtension (fun y => P y * g (dt y)) X = HaarDensityExtension P X * g (lD X) :=
  ex0_mul_div_md_det_pow (fun X : Mx n 𝕜 => (of X).det) dt (fun _ _ => rfl) P g X

theorem IG_eq_integral_UU (μ : Measure 𝕜) (P : GL (Fin n) 𝕜 → ℂ) (g : 𝕜ˣ → ℂ) : GeneralLinearIntegral μ (fun y => P y * g (dt y)) = ∫ X, HaarDensityExtension P X * g (lD X) ∂muM μ n n :=
  integral_congr_ae (Eventually.of_forall fun X => UU_mul_comp_dt P g X)

theorem integrable_UU_of_IGc (μ : Measure 𝕜) (P : GL (Fin n) 𝕜 → ℂ) (g : 𝕜ˣ → ℂ) (h : IGc μ (fun y => P y * g (dt y))) : Integrable (fun X => HaarDensityExtension P X * g (lD X)) (muM μ n n) :=
  Integrable.congr h (Eventually.of_forall fun X => UU_mul_comp_dt P g X)

theorem int_all (μ : Measure 𝕜) (P : GL (Fin n) 𝕜 → ℂ) (h : ∀ ρ : ℝ, ∃ σ : ℝ, 0 < σ ∧ IGc μ (fun x => P x * (md (dt x).val ^ (σ + ρ) : ℝ))) :
    ∃ σ₀ : ℝ, ∀ t : ℝ, σ₀ < t → Integrable (fun X => HaarDensityExtension P X * (md (lD X).val ^ t : ℝ)) (muM μ n n) := by
  obtain ⟨σ, -, h0⟩ := h 0
  refine ⟨σ + 0, fun t ht => ?_⟩
  obtain ⟨σ', hp, h1⟩ := h t
  have hm : Measurable fun X : Mx n 𝕜 => md (lD X).val := by
    have := FiniteDimensional.proper_rclike 𝕜 𝕜
    have := GeneralLinearForms.Proofs₂.UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
    exact continuous_modulus₄.measurable.comp (Units.continuous_val.measurable.comp measurable_lD)
  exact interp _ (HaarDensityExtension P) (fun X => md (lD X).val) hm (fun X => md_pos (lD X).ne_zero) (σ + 0) t (σ' + t) ht.le (by linarith)
    (integrable_UU_of_IGc μ P (fun t => ((md t.val ^ (σ + 0) : ℝ) : ℂ)) h0) (integrable_UU_of_IGc μ P (fun u => ((md u.val ^ (σ' + t) : ℝ) : ℂ)) h1)

theorem growthCondition_of_bounded (w : GL (Fin n) 𝕜 → ℂ) (hw : Continuous w) (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) : LG (MonoidHom.id (GL (Fin n) 𝕜)) w :=
  ⟨0, fun g => ⟨hw.comp (continuous_const.mul continuous_id), C, fun x _ _ _ => by simpa using hC _⟩⟩

theorem int_L (hgi : ArchimedeanWhittakerIntegrals.St_gi) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (w : GL (Fin n) 𝕜 → ℂ) (hw : Continuous w) (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C)
    (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : GL (Fin n) 𝕜) (r : ℝ) :
    (∃ σ₀ : ℝ, ∀ t : ℝ, σ₀ < t → Integrable (fun X => HaarDensityExtension (fun x => Ψ x.val * w (g * x) * (md (dt x).val ^ r : ℝ)) X * (md (lD X).val ^ t : ℝ)) (muM μ n n)) ∧
    ∃ σ₀ : ℝ, ∀ t : ℝ, σ₀ < t → Integrable (fun X => HaarDensityExtension (fun x => Ψ x.val * w (g * x⁻¹) * (md (dt x).val ^ r : ℝ)) X * (md (lD X).val ^ t : ℝ)) (muM μ n n) := by
  constructor
  · refine int_all μ _ fun ρ => ?_
    obtain ⟨σ, hp, h1, -, -⟩ := hgi 𝕜 μ hμ n _ (MonoidHom.id _) w (growthCondition_of_bounded w hw C hC) (ρ + r) Ψ g
    refine ⟨σ, hp, ?_⟩
    convert h1 using 2 with x
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (md_pos (dt x).ne_zero)]
    simp only [MonoidHom.id_apply]; congr 3; ring
  · refine int_all μ _ fun ρ => ?_
    obtain ⟨σ, hp, -, h1, -⟩ := hgi 𝕜 μ hμ n _ (MonoidHom.id _) w (growthCondition_of_bounded w hw C hC) (ρ + r) Ψ g
    refine ⟨σ, hp, ?_⟩
    convert h1 using 2 with x
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (md_pos (dt x).ne_zero)]
    simp only [MonoidHom.id_apply]; congr 3; ring

end GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
