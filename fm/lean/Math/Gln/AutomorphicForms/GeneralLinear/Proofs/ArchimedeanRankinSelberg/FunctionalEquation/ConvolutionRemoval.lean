import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.ParameterContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionRemoval
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.ConvolutionFunctionalEquation

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → St_smear := by
  intro hch hu hcv hgi hfm 𝕜 _ _ _ μ hμ n H _ j w kL kR hw hkL hkR hFE a Ψ g
  have := hμ.1
  obtain ⟨σ, -, i1, -, j1⟩ := hgi 𝕜 μ hμ.1 n H j w hw (((n : ℝ) - 1) / 2) Ψ g
  obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hμ n Ψ
  obtain ⟨σ', -, -, i2, j2⟩ := hgi 𝕜 μ hμ.1 n H j w hw (((n : ℝ) + 1) / 2) Ψ' g
  obtain ⟨C, hC⟩ := hkL.2 σ
  obtain ⟨C', hC'⟩ := hkR.2 (-σ')
  have p1 : IGc μ (fun x : GL (Fin n) 𝕜 => Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) * ((md (dt x).val ^ σ : ℝ) : ℂ)) := by
    refine (congrArg (IGc μ) (funext fun x => ?_)).mp i1
    rw [Real.rpow_add (md_pos (dt x).ne_zero)]; push_cast; ring
  have p2 : IGc μ (fun x : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ x.val * w (g * j x⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ) * ((md ((dt x)⁻¹).val ^ (-σ') : ℝ) : ℂ)) := by
    refine (congrArg (IGc μ) (funext fun x => ?_)).mp i2
    have hx : Ψ' x.val = MatrixFourierTransform₂ μ Ψ x.val := hΨ' x.val
    rw [Real.rpow_add (md_pos (dt x).ne_zero), hx, Units.val_inv_eq_inv_val, modulus_inv₃, Real.inv_rpow (modulus_nonneg₆ _), Real.rpow_neg (modulus_nonneg₆ _), inv_inv]
    push_cast; ring
  have c1 := cont μ (fun x => Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) dt kL σ C p1 hkL.1 hC (fun b => by
    refine (congrArg (IGc μ) (funext fun x => ?_)).mp (j1 _ (((hch 𝕜).2.2.2.2.2.2.2 kL hkL).2.2.1 b)).1
    ring)
  have c2 := cont μ (fun x => MatrixFourierTransform₂ μ Ψ x.val * w (g * j x⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ)) (fun x => (dt x)⁻¹) kR (-σ') C' p2 hkR.1 hC' (fun b => by
    refine (congrArg (IGc μ) (funext fun x => ?_)).mp (j2 _ (((hch 𝕜).2.2.2.2.2.2.2 kR hkR).2.2.1 b)).2
    have hx : Ψ' x.val = MatrixFourierTransform₂ μ Ψ x.val := hΨ' x.val
    rw [hx]; ring)
  have key := vanish hu μ hμ.1 _ _ c1 c2 a (fun k hk => by
    have s1 := swap μ n (fun x => Ψ x.val * w (g * j x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) dt (fun x => (of x).det) (det_meas n)
      detUnit_unit_val k kL a σ C p1 (integrable_kernel_mul_modulus_rpow hch hcv μ hμ.1 k hk _) hkL.1 hC
    have s2 := swap μ n (fun x => MatrixFourierTransform₂ μ Ψ x.val * w (g * j x⁻¹) * (md (dt x).val ^ (((n : ℝ) + 1) / 2) : ℝ)) (fun x => (dt x)⁻¹)
      (fun x => ((of x).det)⁻¹) (det_meas n).inv (fun x h => by rw [Units.val_inv_eq_inv_val, detUnit_unit_val]) k kR a (-σ') C' p2
      (integrable_kernel_mul_modulus_rpow hch hcv μ hμ.1 k hk _) hkR.1 hC'
    refine s1.symm.trans (Eq.trans ?_ s2)
    refine Eq.trans ?_ ((hFE k hk a Ψ g).trans ?_)
    · congr 1; funext x; ring
    · congr 1; funext x; rw [div_eq_mul_inv]; ring)
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1; funext x; ring
  · congr 1; funext x; rw [div_eq_mul_inv a]; ring

end GeneralLinearForms.Proofs₂.ConvolutionRemoval
