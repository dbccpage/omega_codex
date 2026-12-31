import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.LiftFormula
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Complex
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {Sg : Finset (RamanujanSelberg.Pl k)} {ν : Measure (ArtinGalois.Pair.Dat k)}
  {s : ∀ {m : ℕ}, (Fin m → Form k) → ArtinGalois.Pair.Dat k → Fin m → ℝ}

theorem Lν_fin [IsFiniteMeasure ν] {m : ℕ} (π : Fin m → Form k) : IsFiniteMeasure (Lν Sg ν s π) := by
  unfold Lν
  split_ifs
  · constructor
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun g _ => measure_lt_top _ _
  · infer_instance

def sliceSpectralMeasure (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) [IsFiniteMeasure ν]
    (s : ∀ {m : ℕ}, (Fin m → Form k) → ArtinGalois.Pair.Dat k → Fin m → ℝ) (hs : ∀ {m : ℕ} (R : Fin m → Form k), Measurable (s R))
    (d : ArtinGalois.Pair.Dat k → ℂ) (hd : Measurable d) (hd1 : ∀ x, ‖d x‖ ≤ 1) : ConfigurationMeasure k where
  ν π := Lν Sg ν s π
  d π t := d (configurationDatum Sg π t)
  fin m π := by
    have := countable_finitePlaces k
    exact ⟨Lν_fin π, hd.comp (continuous_configurationDatum Sg π).measurable, fun t => hd1 _⟩
  sym m π e := ⟨Lν_sym hs π e, fun t => by rw [configurationDatum_perm]⟩

theorem ident1 (hF : ConfigurationMultiplicityOneOff Sg) (hs : ∀ {m : ℕ} (R : Fin m → Form k), Measurable (s R))
    (hsec : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → ∀ y ∈ Set.range (configurationDatum Sg R), configurationDatum Sg R (s R y) = y)
    (hAm : ∀ {m : ℕ} (R : Fin m → Form k), IsUnramifiedConfiguration Sg R → MeasurableSet (Set.range (configurationDatum Sg R)))
    [IsFiniteMeasure ν] (d : ArtinGalois.Pair.Dat k → ℂ) (hd : Measurable d) (hd1 : ∀ x, ‖d x‖ ≤ 1) (r : ℕ)
    (hae : ∀ᵐ x ∂ν, (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, x v 0 = (r : ℂ))
    {m : ℕ} (π : Fin m → Form k) (hr : ∑ a, (π a).out.1.n = r) (F : (Fin m → ℝ) → ℂ) (hFm : Measurable F)
    (hFb : ∃ B, ∀ t, ‖F t‖ ≤ B) :
    ∫ x, ArtinGalois.SliceCentralCharacter.lift Sg π F x * d x ∂ν = ∫ t, F t * d (configurationDatum Sg π t) ∂(Lν Sg ν s π) := by
  by_cases hπ : IsUnramifiedConfiguration Sg π
  · obtain ⟨B, hB⟩ := hFb
    rw [int_L hs hsec hAm π hπ F hFm B hB d hd hd1, ← integral_indicator (hAm _ (isUnramifiedConfiguration_rep π hπ))]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [lift_eq hF hsec π hπ F x hx.1 (fun v hv => by rw [hx.2 v hv, hr])]
    by_cases hxA : x ∈ Set.range (configurationDatum Sg (rep π))
    · simp only [Set.indicator_of_mem hxA]
    · simp only [Set.indicator_of_notMem hxA, zero_mul]
  · have h0 : Lν Sg ν s π = 0 := by simp [Lν, hπ]
    rw [h0, integral_zero_measure]
    simp only [lift_zero π hπ, zero_mul, integral_zero]
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
