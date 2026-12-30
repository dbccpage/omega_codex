import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.MellinTransformEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.GammaDuplication
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter (cancel)
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_det_unit continuous_modulus₄)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem ch0_cont (s : ℂ) : Continuous fun y : GL (Fin n) 𝕜 => ch (0, s) (dt y) := by
  simp only [ch0]
  refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).cexp
  exact (continuous_modulus₄.comp (Units.continuous_val.comp continuous_det_unit)).log fun y => (md_pos (dt y).ne_zero).ne'

theorem ch0_ne (s : ℂ) (t : 𝕜ˣ) : ch (0, s) t ≠ 0 := by rw [ch0]; exact Complex.exp_ne_zero _

theorem exA (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (w : GL (Fin n) 𝕜 → ℂ) (hw : Continuous w) (h1 : w 1 ≠ 0) (s : ℂ) :
    ∃ β : 𝓢(Mx n 𝕜, ℂ), Cpt β ∧ GodementJacquetIntegralLeft μ (MonoidHom.id _) w β (0, s) 1 ≠ 0 := by
  have hp1 : ((md (dt (1 : GL (Fin n) 𝕜)).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (md_pos (dt (1 : GL (Fin n) 𝕜)).ne_zero) _).ne'
  obtain ⟨β₀, c₀, z₀⟩ := exists_compactSupport_groupIntegral_ne_zero μ (fun y => w y * ch (0, s) (dt y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ))
    ((hw.mul (ch0_cont _)).mul (continuous_modulus_det_rpow _)) (mul_ne_zero (mul_ne_zero h1 (ch0_ne _ _)) hp1)
  refine ⟨β₀, c₀, fun h => z₀ ?_⟩
  rw [← h]; unfold GodementJacquetIntegralLeft
  congr 1; funext y; rw [MonoidHom.id_apply, one_mul]; ring

theorem exB (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (w : GL (Fin n) 𝕜 → ℂ) (hw : Continuous w) (h1 : w 1 ≠ 0) (s : ℂ) :
    ∃ β : 𝓢(Mx n 𝕜, ℂ), Cpt β ∧ GodementJacquetIntegralRight μ (MonoidHom.id _) w β (0, s) 1 ≠ 0 := by
  have hp1 : ((md (dt (1 : GL (Fin n) 𝕜)).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (md_pos (dt (1 : GL (Fin n) 𝕜)).ne_zero) _).ne'
  obtain ⟨β₀, c₀, z₀⟩ := exists_compactSupport_groupIntegral_ne_zero μ (fun y => w y⁻¹ / ch (0, s) (dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ))
    (((hw.comp continuous_inv).div (ch0_cont _) fun y => ch0_ne _ _).mul (continuous_modulus_det_rpow _))
    (mul_ne_zero (div_ne_zero (by rw [inv_one]; exact h1) (ch0_ne _ _)) hp1)
  refine ⟨β₀, c₀, fun h => z₀ ?_⟩
  rw [← h]; unfold GodementJacquetIntegralRight
  congr 1; funext y; rw [MonoidHom.id_apply, one_mul]; ring

theorem local_pair (hfm : ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion) (hM : ArchimedeanWhittakerIntegrals.WeakEquationOfEntire) (hgi : ArchimedeanWhittakerIntegrals.St_gi) (hkin : ExistsRadialKernelOfMellin) (μ : Measure 𝕜) (hSD : IsSelfDualMeasure μ)
    (w : GL (Fin n) 𝕜 → GL (Fin n) 𝕜 → ℂ) (hw : ∀ x', Continuous (w x')) (C : ℝ) (hC : ∀ x' x, ‖w x' x‖ ≤ C) (h1 : w 1 1 ≠ 0)
    (D N : ℂ → ℂ) (σ : ℝ) (hD : ∃ s, σ < s.re ∧ D s ≠ 0) (hN : ∃ s, σ < s.re ∧ N s ≠ 0)
    (hI : ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x₀ x' : GL (Fin n) 𝕜), ∃ I : ℂ → ℂ, IsEntireBoundedInStrips I ∧ ∀ s : ℂ, σ < s.re →
      I s = D s * GodementJacquetIntegralLeft μ (MonoidHom.id _) (w x') Ψ (0, s) x₀ ∧ I (1 - s) = N s * GodementJacquetIntegralRight μ (MonoidHom.id _) (w x') (MatrixFourierTransform₂ μ Ψ) (0, 1 - s) x₀) :
    ∃ kL kR : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity kL ∧ IsRapidDecayAtZeroAndInfinity kR ∧ (∃ s, UnitsMellinTransform μ kL (0, s) ≠ 0) ∧ (∃ s, UnitsMellinTransform μ kR (0, s) ≠ 0) ∧ ∀ x', FEk μ (MonoidHom.id _) kL kR (w x') := by
  have := hSD.1
  obtain ⟨s₁, hs₁, hD₁⟩ := hD
  obtain ⟨s₂, hs₂, hN₂⟩ := hN
  obtain ⟨β₀, c₀, zA⟩ := exA μ (w 1) (hw 1) h1 s₁
  obtain ⟨β₁, c₁, zB⟩ := exB μ (w 1) (hw 1) h1 (1 - s₂)
  obtain ⟨Ψ₁, hΨ₁⟩ := exists_matrixFourier_eq hfm μ hSD β₁
  have bA := boundedOnStrips_ZL μ β₀ c₀ (w 1) (hw 1) 1
  have bB := boundedOnStrips_ZR μ β₁ c₁ (w 1) (hw 1) 1
  obtain ⟨I₀, b₀, e₀⟩ := hI β₀ 1 1
  obtain ⟨I₁, b₁, e₁⟩ := hI Ψ₁ 1 1
  rw [hΨ₁] at e₁
  obtain ⟨kL, dL, iL, mL⟩ := hkin 𝕜 μ _ hSD.1 (GS_exp_sq_mul_of_boundedOnStrips (boundedOnStrips_mul b₀ bB))
  obtain ⟨kR, dR, iR, mR⟩ := hkin 𝕜 μ _ hSD.1 (GS_exp_sq_mul_of_boundedOnStrips (boundedOnStrips_mul b₁ bA))
  refine ⟨kL, kR, dL, dR, ?_, ?_, fun x' a Ψ x₀ => ?_⟩
  · by_contra hc
    push Not at hc
    refine zB (cancel b₀.1 bB.1 ⟨s₁, by rw [(e₀ s₁ hs₁).1]; exact mul_ne_zero hD₁ zA⟩ (fun s => ?_) _)
    have := hc s
    rw [mL] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  · by_contra hc
    push Not at hc
    refine zA (cancel b₁.1 bA.1 ⟨1 - s₂, by rw [(e₁ s₂ hs₂).2]; exact mul_ne_zero hN₂ zB⟩ (fun s => ?_) _)
    have := hc s
    rw [mR] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  · obtain ⟨I, bI, eI⟩ := hI Ψ x₀ x'
    obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hSD n Ψ
    refine functionalEquation_kernel_pointwise hM hgi μ hSD.1 (w x') (hw x') C (hC x') kL kR dL dR iL iR _ (GS_exp_sq_mul_of_boundedOnStrips (boundedOnStrips_mul (boundedOnStrips_mul bA bB) bI)) |σ| Ψ Ψ' hΨ' x₀
      (fun s hs => ?_) (fun s hs => ?_) a
    · have h : σ < s.re := (le_abs_self σ).trans_lt hs
      rw [mL, (e₀ s h).1, (eI s h).1]; ring
    · have h : σ < (1 - s).re := by
        have := le_abs_self σ
        have := abs_nonneg σ
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have q₁ := (e₁ _ h).2
      have q := (eI _ h).2
      rw [sub_sub_cancel] at q₁ q
      rw [mR, q₁, q]; ring

end GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
