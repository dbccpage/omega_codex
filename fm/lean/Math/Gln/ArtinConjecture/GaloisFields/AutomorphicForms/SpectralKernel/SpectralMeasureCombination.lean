import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.ComplexMeasureCombination
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.WhittakerCoefficientLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.WhittakerFunctional
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureMeasurability
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem spectralMeasure_finite_combination (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {ι : Type} (u : Finset ι) (a : ι → ℂ) (w : ι → RamanujanSelberg.G k r → ℂ)
    (hw : ∀ i ∈ u, Good (w i)) (ν : ι → Measure (Dat k)) (d : ι → Dat k → ℂ)
    (hSM : ∀ i ∈ u, Z.IsWhittakerSpectralMeasure Sg (w i) (ν i) (d i)) :
    ∃ ν' d', Z.IsWhittakerSpectralMeasure Sg (fun g => ∑ i ∈ u, a i * w i g) ν' d' ∧ ∀ F : Dat k → ℂ, Measurable F →
      (∃ M, ∀ x, ‖F x‖ ≤ M) → ∫ x, F x * d' x ∂ν' = ∑ i ∈ u, a i * ∫ x, F x * d i x ∂ν i := by
  classical
  let ν1 : ι → Measure (Dat k) := fun i => if i ∈ u then ν i else 0
  let d1 : ι → Dat k → ℂ := fun i => if i ∈ u then d i else 0
  have hf : ∀ i, IsFiniteMeasure (ν1 i) := fun i => by
    by_cases hi : i ∈ u
    · simp only [ν1, if_pos hi]; exact (hSM i hi).1
    · simp only [ν1, if_neg hi]; infer_instance
  have hdm : ∀ i, Measurable (d1 i) := fun i => by
    by_cases hi : i ∈ u
    · simp only [d1, if_pos hi]; exact (hSM i hi).2.1
    · simp only [d1, if_neg hi]; exact measurable_const
  have hd1 : ∀ i x, ‖d1 i x‖ ≤ 1 := fun i x => by
    by_cases hi : i ∈ u
    · simp only [d1, if_pos hi]; exact (hSM i hi).2.2.1 x
    · simp only [d1, if_neg hi, Pi.zero_apply, norm_zero]; exact zero_le_one
  have hν1 : ∀ i ∈ u, ν1 i = ν i := fun i hi => if_pos hi
  have hd1' : ∀ i ∈ u, d1 i = d i := fun i hi => if_pos hi
  obtain ⟨ν', d', hfin, hmeas, hbd, hae, hint⟩ := comb u a ν1 d1 hdm hd1
  have hsum : ∀ f : Dat k → ℂ, (∀ i ∈ u, Integrable f (ν i)) →
      Integrable f ν' ∧ ∫ x, f x * d' x ∂ν' = ∑ i ∈ u, a i * ∫ x, f x * d i x ∂ν i := fun f hfi => by
    obtain ⟨h1, h2⟩ := hint f fun i hi => by rw [hν1 i hi]; exact hfi i hi
    refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i hi => by rw [hν1 i hi, hd1' i hi])⟩
  refine ⟨ν', d', ⟨hfin, hmeas, hbd, hae _ fun i hi => by rw [hν1 i hi]; exact (hSM i hi).2.2.2.1, fun l hl => ?_⟩,
    fun F hF ⟨M, hM⟩ => (hsum F fun i hi => ?_).2⟩
  · obtain ⟨h1, h2⟩ := hsum _ fun i hi => ((hSM i hi).2.2.2.2 l hl).1
    refine ⟨h1, h2.trans ?_⟩
    rw [word_lin, whittakerCoefficient_one_sum_mul Z u a _ fun i hi => word_good l (hw i hi)]
    exact Finset.sum_congr rfl fun i hi => by rw [((hSM i hi).2.2.2.2 l hl).2]
  · haveI := (hSM i hi).1
    exact (integrable_const M).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hM)

theorem continuous_projectionToPlaces₂ (T : Finset (RamanujanSelberg.Pl k)) : Continuous (prT (r := r) T) := by
  refine continuous_pi fun w => ?_
  have hφ : Continuous fun a : RamanujanSelberg.Ad k => a.2 w.1 := (RestrictedProduct.continuous_eval w.1).comp continuous_snd
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Units.continuous_val.matrix_map hφ
  · have : (fun g : RamanujanSelberg.G k r => ((cpt w.1 g)⁻¹ : GL (Fin r) (w.1.adicCompletion k)).val) =
        fun g => (g⁻¹).val.map fun a => a.2 w.1 := funext fun g => by rw [← map_inv]; rfl
    simp only [prT]
    rw [this]; exact Units.continuous_coe_inv.matrix_map hφ

example (T : Finset (RamanujanSelberg.Pl k)) : SecondCountableTopology (GT T r) := inferInstance
example (T : Finset (RamanujanSelberg.Pl k)) : T2Space (GT T r) := inferInstance

end ArtinGaloisProofs.SpectralMeasureMeasurability
