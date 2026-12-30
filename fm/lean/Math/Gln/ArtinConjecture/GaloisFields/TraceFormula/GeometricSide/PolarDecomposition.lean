import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.MonomialSplitting
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

lemma wd_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (f : α → β) (hf : Measurable f)
    (g : β → ℝ≥0∞) (hg : Measurable g) : (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs), setLIntegral_map hs hg hf]
  rfl

def sg (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
lemma norm_sign_le_one (z : ℂ) : ‖sg z‖ ≤ 1 := by
  unfold sg; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self_le_one _
lemma phase_mul_norm (z : ℂ) : sg z * (‖z‖ : ℂ) = z := by
  unfold sg
  by_cases h : z = 0
  · simp [h]
  · exact div_mul_cancel₀ z (by simpa using h)
lemma norm_sg_eq_one {z : ℂ} (h : z ≠ 0) : ‖sg z‖ = 1 := by
  unfold sg; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self (norm_ne_zero_iff.2 h)
lemma measurable_sg₂ : Measurable sg := measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)

lemma perm_meas {m : ℕ} (e : Equiv.Perm (Fin m)) : Measurable fun t : Fin m → ℝ => t ∘ e :=
  CompatibilityTheory.measurable_pi_lambda _ fun a => measurable_pi_apply _

variable {k : Fld} [NumberField k] [IsCMField k]

def polarFormMeasure (Λ0 : ℕ → ConfigurationMeasure k) (rk : ∀ {m : ℕ}, (Fin m → Form k) → ℕ) (E0 : ∀ {m : ℕ}, (Fin m → Form k) → (Fin m → ℝ) → ℂ)
    (hE : ∀ m (π : Fin m → Form k), Measurable (E0 π)) (hB : ∀ m (π : Fin m → Form k), ∃ B, ∀ t, ‖(E0 π t)⁻¹‖ ≤ B)
    (hr : ∀ m (π : Fin m → Form k) (e : Equiv.Perm (Fin m)), rk (π ∘ e) = rk π)
    (hs : ∀ m (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) t, E0 (π ∘ e) (t ∘ e) = E0 π t) : ConfigurationMeasure k where
  ν := fun {m} π => ((Λ0 (rk π)).ν π).withDensity fun t => ENNReal.ofReal ‖(Λ0 (rk π)).d π t / E0 π t‖
  d := fun {m} π t => sg ((Λ0 (rk π)).d π t / E0 π t)
  fin := fun m π => by
    obtain ⟨B, hB⟩ := hB m π
    haveI := ((Λ0 (rk π)).fin m π).1
    refine ⟨⟨?_⟩, measurable_sg₂.comp ((((Λ0 (rk π)).fin m π).2.1).div (hE m π)), fun t => norm_sign_le_one _⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (?_ : _ ≤ max B 0)) ?_
    · rw [div_eq_mul_inv, norm_mul]
      calc ‖(Λ0 (rk π)).d π t‖ * ‖(E0 π t)⁻¹‖ ≤ 1 * max B 0 :=
            mul_le_mul (((Λ0 (rk π)).fin m π).2.2 t) ((hB t).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
        _ = max B 0 := one_mul _
    · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  sym := fun m π e => by
    have h := hr m π e
    have hs' := ((Λ0 (rk π)).sym m π e)
    refine ⟨?_, fun t => ?_⟩
    · simp only [h]
      rw [hs'.1, wd_map _ (fun x => x ∘ e) (perm_meas e)
        (fun t => ENNReal.ofReal ‖(Λ0 (rk π)).d (π ∘ e) t / E0 (π ∘ e) t‖) (ENNReal.measurable_ofReal.comp
        (measurable_norm.comp ((((Λ0 (rk π)).fin m (π ∘ e)).2.1).div (hE m (π ∘ e)))))]
      congr 2; funext t; simp only [Function.comp_apply]
      rw [hs'.2 t, hs m π e t]
    · simp only [h]
      rw [hs'.2 t, hs m π e t]

section
variable (Λ0 : ℕ → ConfigurationMeasure k) (rk : ∀ {m : ℕ}, (Fin m → Form k) → ℕ) (E0 : ∀ {m : ℕ}, (Fin m → Form k) → (Fin m → ℝ) → ℂ)
    (hE : ∀ m (π : Fin m → Form k), Measurable (E0 π)) (hB : ∀ m (π : Fin m → Form k), ∃ B, ∀ t, ‖(E0 π t)⁻¹‖ ≤ B)
    (hr : ∀ m (π : Fin m → Form k) (e : Equiv.Perm (Fin m)), rk (π ∘ e) = rk π)
    (hs : ∀ m (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) t, E0 (π ∘ e) (t ∘ e) = E0 π t)

lemma integral_mul_mkOm_d {m : ℕ} (π : Fin m → Form k) (G : (Fin m → ℝ) → ℂ) :
    ∫ t, G t * (polarFormMeasure Λ0 rk E0 hE hB hr hs).d π t ∂(polarFormMeasure Λ0 rk E0 hE hB hr hs).ν π =
      ∫ t, G t * ((Λ0 (rk π)).d π t / E0 π t) ∂(Λ0 (rk π)).ν π := by
  show ∫ t, G t * sg ((Λ0 (rk π)).d π t / E0 π t) ∂(((Λ0 (rk π)).ν π).withDensity
    fun t => ENNReal.ofReal ‖(Λ0 (rk π)).d π t / E0 π t‖) = _
  have hq : Measurable fun t => ‖(Λ0 (rk π)).d π t / E0 π t‖ :=
    measurable_norm.comp ((((Λ0 (rk π)).fin m π).2.1).div (hE m π))
  rw [wd_int _ hq]
  congr 1; funext t
  have := phase_mul_norm ((Λ0 (rk π)).d π t / E0 π t)
  rw [max_eq_left (norm_nonneg _)]
  linear_combination G t * this

lemma ae_norm_mkOm_d_eq_one {m : ℕ} (π : Fin m → Form k) :
    ∀ᵐ t ∂(polarFormMeasure Λ0 rk E0 hE hB hr hs).ν π, ‖(polarFormMeasure Λ0 rk E0 hE hB hr hs).d π t‖ = 1 := by
  show ∀ᵐ t ∂(((Λ0 (rk π)).ν π).withDensity fun t => ENNReal.ofReal ‖(Λ0 (rk π)).d π t / E0 π t‖),
    ‖sg ((Λ0 (rk π)).d π t / E0 π t)‖ = 1
  have hq : Measurable fun t => (Λ0 (rk π)).d π t / E0 π t := (((Λ0 (rk π)).fin m π).2.1).div (hE m π)
  rw [ae_withDensity_iff (f := fun t => ENNReal.ofReal ‖(Λ0 (rk π)).d π t / E0 π t‖)
    (ENNReal.measurable_ofReal.comp (measurable_norm.comp hq))]
  refine ae_of_all _ fun t ht => norm_sg_eq_one fun h0 => ht ?_
  rw [h0, norm_zero, ENNReal.ofReal_zero]
end

end ArtinGaloisProofs.GeometricSideMeanSymmetry
