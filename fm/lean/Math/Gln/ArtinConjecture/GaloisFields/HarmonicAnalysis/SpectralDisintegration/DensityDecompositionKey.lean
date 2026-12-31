import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.IsometricExtensionKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation

section mom
variable {X : Type} [MeasurableSpace X]

def dm (ρ : Measure X) (g : X → ℝ) (G₀ : X → ℝ) : Measure ℝ := (ρ.withDensity fun x => ENNReal.ofReal (g x)).map G₀

theorem isFiniteMeasure_dm (ρ : Measure X) [IsFiniteMeasure ρ] {g : X → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (G₀ : X → ℝ) : IsFiniteMeasure (dm ρ g G₀) := by
  have : IsFiniteMeasure (ρ.withDensity fun x => ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hg.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)).2
  exact Measure.isFiniteMeasure_map _ _

theorem integral_dm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : Measure X) {g : X → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {G₀ : X → ℝ} (hG₀ : Measurable G₀) {φ : ℝ → E} (hφ : StronglyMeasurable φ) :
    ∫ t, φ t ∂(dm ρ g G₀) = ∫ x, g x • φ (G₀ x) ∂ρ := by
  unfold dm
  have hm : Measurable fun x => (g x).toNNReal := hg.real_toNNReal
  have e : (fun x => ENNReal.ofReal (g x)) = fun x => ((g x).toNNReal : ℝ≥0∞) := rfl
  rw [integral_map hG₀.aemeasurable hφ.aestronglyMeasurable, e, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hg0 x)]
end mom

end ArtinGaloisProofs.SpectralDisintegrationKey
