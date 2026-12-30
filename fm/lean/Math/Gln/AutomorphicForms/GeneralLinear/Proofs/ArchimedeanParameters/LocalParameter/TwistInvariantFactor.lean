import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.DeterminantLemmas

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] {n : ℕ} {H : Type} [Group H]

theorem GG_mul_of_invariant (μ : Measure 𝕜) (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) (w ρ : H → ℂ) (hρ : ∀ g y, ρ (g * j y) = ρ g) (hw : GG μ j L w) :
    GG μ j L fun g => w g * ρ g := by
  obtain ⟨⟨r, hr⟩, hF⟩ := hw
  refine ⟨⟨r, fun g => ?_⟩, fun i k₀ hk a Ψ g => ?_⟩
  · obtain ⟨h1, B, hB⟩ := hr g
    simp only [hρ]
    refine ⟨h1.mul continuous_const, B * ‖ρ g‖, fun x C hC hx => ?_⟩
    rw [norm_mul]
    calc _ ≤ B * C ^ r * ‖ρ g‖ := mul_le_mul_of_nonneg_right (hB x C hC hx) (norm_nonneg _)
      _ = _ := by ring
  · have := hF i k₀ hk a Ψ g
    simp only [hρ]
    have e1 : ∀ (K : GL (Fin n) 𝕜 → ℂ) (K' : GL (Fin n) 𝕜 → ℂ) (K'' : GL (Fin n) 𝕜 → ℂ) (V : GL (Fin n) 𝕜 → ℂ),
        GeneralLinearIntegral μ (fun x => K x * (V x * ρ g) * K' x * K'' x) = GeneralLinearIntegral μ (fun x => K x * V x * K' x * K'' x) * ρ g := by
      intro K K' K'' V
      rw [mul_comm, ← GeneralLinearForms.Proofs₂.WhittakerTranslation.glIntegral_const_mul₂]
      congr 1; funext x; ring
    rw [e1 (fun x => Ψ x.val) _ _ (fun x => w (g * j x)), e1 (fun y => MatrixFourierTransform₂ μ Ψ y.val) _ _ (fun y => w (g * j y⁻¹)), this]

end GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
