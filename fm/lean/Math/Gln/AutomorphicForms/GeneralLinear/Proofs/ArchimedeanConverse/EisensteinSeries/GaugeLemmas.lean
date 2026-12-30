import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.InducingSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.ConvolutionIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.DescentLeftSide (glIntegral_const_mul)
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} {H : Type} [Group H]

lemma gg_id_comp_mul (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) (w : H → ℂ) (hw : GG μ j L w) (h : H) :
    GG μ (MonoidHom.id _) L fun x => w (h * j x) := by
  obtain ⟨⟨r, hr⟩, hF⟩ := hw
  refine ⟨⟨r, fun g => ?_⟩, fun i k₀ hk a Ψ g => ?_⟩
  · have := hr (h * j g)
    simpa only [MonoidHom.id_apply, map_mul, mul_assoc] using this
  · have := hF i k₀ hk a Ψ (h * j g)
    simpa only [MonoidHom.id_apply, map_mul, mul_assoc] using this

lemma gg_of_forall_gg_id (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) (w : H → ℂ) (hl : LG j w)
    (hw : ∀ g, GG μ (MonoidHom.id _) L fun x => w (g * j x)) : GG μ j L w := by
  refine ⟨hl, fun i k₀ hk a Ψ g => ?_⟩
  have := (hw g).2 i k₀ hk a Ψ 1
  simpa only [MonoidHom.id_apply, one_mul] using this

lemma gaugeCondition_const_mul (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) (w : H → ℂ) (hw : GG μ j L w) (K : ℂ) :
    GG μ j L fun g => K * w g := by
  obtain ⟨⟨r, hr⟩, hF⟩ := hw
  refine ⟨⟨r, fun g => ?_⟩, fun i k₀ hk a Ψ g => ?_⟩
  · obtain ⟨h1, B, hB⟩ := hr g
    refine ⟨continuous_const.mul h1, ‖K‖ * B, fun x C hC hx => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB x C hC hx) (norm_nonneg _)
  · have := hF i k₀ hk a Ψ g
    have e1 : ∀ (F : GL (Fin n) 𝕜 → ℂ) (c d : GL (Fin n) 𝕜 → ℂ) (y : GL (Fin n) 𝕜 → H),
        GeneralLinearIntegral μ (fun x => F x * (K * w (y x)) * c x * d x) = K * GeneralLinearIntegral μ (fun x => F x * w (y x) * c x * d x) := fun F c d y => by
      rw [← glIntegral_const_mul]; congr 1; funext x; ring
    rw [e1 (fun x => Ψ x.val) _ (fun x => ((md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)) (fun x => g * j x),
      e1 (fun y => MatrixFourierTransform₂ μ Ψ y.val) _ (fun y => ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ)) (fun y => g * j y⁻¹), this]

lemma gaugeCondition_congr (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) {w w' : H → ℂ} (hw : GG μ j L w) (h : ∀ g, w' g = w g) : GG μ j L w' := by
  have : w' = w := funext h
  rw [this]; exact hw

end GeneralLinearForms.Proofs₂.EisensteinSections
