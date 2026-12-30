import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.BumpFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.AngularPart
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RealOrComplex

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralWeightLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem continuous_detUnit₂ : Continuous (dt : GL (Fin n) 𝕜 → 𝕜ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩

def wF (Ψ : Mx n 𝕜 → ℂ) (x : CharacterEntry) (y : GL (Fin n) 𝕜) : ℂ := Ψ y.val * (ch x (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ))

theorem modulus_unit_ne_zero (t : 𝕜ˣ) : md t.val ≠ 0 := (GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.md_pos t.ne_zero).ne'

theorem continuous_char_mul_modulus_rpow (x : CharacterEntry) : Continuous fun y : GL (Fin n) 𝕜 => ch x (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) :=
  ((GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.continuous_quasiChar GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main x).comp continuous_detUnit₂).mul (Complex.continuous_ofReal.comp
    ((GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.continuous_modulus₆.comp (Units.continuous_val.comp continuous_detUnit₂)).rpow_const fun y => Or.inl (modulus_unit_ne_zero _)))

theorem wF_cont (Ψ : Mx n 𝕜 → ℂ) (hΨ : Continuous Ψ) (x : CharacterEntry) : Continuous (wF Ψ x) :=
  (hΨ.comp (show Continuous fun y : GL (Fin n) 𝕜 => (y.val : Mx n 𝕜) from Units.continuous_val)).mul (continuous_char_mul_modulus_rpow x)

theorem wF_int (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : Mx n 𝕜 → ℂ) (hΨ : Cpt Ψ) (x : CharacterEntry) : IGc μ (wF Ψ x) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have s3 : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin n => μ) := inferInstance
  have i3 : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  have hk : Continuous fun y : GL (Fin n) 𝕜 =>
      ch x (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) / (md (dt y).val : ℂ) ^ n :=
    (continuous_char_mul_modulus_rpow x).div ((Complex.continuous_ofReal.comp
      (GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.continuous_modulus₆.comp (Units.continuous_val.comp continuous_detUnit₂))).pow n)
      fun y => pow_ne_zero _ (Complex.ofReal_ne_zero.2 (modulus_unit_ne_zero _))
  obtain ⟨c1, c2, -⟩ := GeneralLinearForms.Proofs₂.GammaFactorGrowth.cpt_mul Ψ hΨ _ hk
  unfold IGc
  refine (c1.integrable_of_hasCompactSupport c2).congr (.of_forall fun X => ?_)
  unfold ex0 wF
  by_cases hu : IsUnit (of X)
  · simp only [dif_pos hu]
    have e1 : ((dt hu.unit).val : 𝕜) = (of X).det := rfl
    have e2 : ((hu.unit : GL (Fin n) 𝕜).val : Mx n 𝕜) = X := rfl
    rw [e1, e2]; ring
  · simp only [dif_neg hu]; simp

theorem localZetaIntegral_eq_integral_weight (μ : Measure 𝕜) (j : GL (Fin n) 𝕜 →* G k n) (w : G k n → ℂ) (Ψ : Mx n 𝕜 → ℂ) (x : CharacterEntry) (g : G k n) :
    GodementJacquetIntegralLeft μ j w Ψ x g = GeneralLinearIntegral μ fun y => wF Ψ x y * w (g * j y) := by
  unfold GodementJacquetIntegralLeft wF
  congr 1; funext y; ring

end GeneralLinearForms.Proofs₂.ZetaIntegralWeightLemmas
