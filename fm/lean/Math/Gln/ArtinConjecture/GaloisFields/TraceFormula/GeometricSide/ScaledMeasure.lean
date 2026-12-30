import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.PolarDecomposition
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k]

def zeroSpectralData : ConfigurationMeasure k where
  ν := fun _ => 0
  d := fun _ _ => 0
  fin := fun m π => ⟨inferInstance, measurable_const, fun t => by simp⟩
  sym := fun m π e => ⟨by simp, fun t => rfl⟩

def permSymmetrization (c : ∀ {m : ℕ}, (Fin m → Form k) → ℝ) {m : ℕ} (π : Fin m → Form k) : ℝ :=
  ∑ e : Equiv.Perm (Fin m), c (π ∘ e)

lemma permSymmetrization_perm (c : ∀ {m : ℕ}, (Fin m → Form k) → ℝ) {m : ℕ} (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) :
    permSymmetrization c (π ∘ e) = permSymmetrization c π :=
  Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun x => rfl

lemma le_permSymmetrization_and_pos (c : ∀ {m : ℕ}, (Fin m → Form k) → ℝ) (hc : ∀ {m : ℕ} (π : Fin m → Form k), 0 < c π) {m : ℕ}
    (π : Fin m → Form k) : c π ≤ permSymmetrization c π ∧ 0 < permSymmetrization c π := by
  have h1 : c π ≤ permSymmetrization c π :=
    Finset.single_le_sum (f := fun e : Equiv.Perm (Fin m) => c (π ∘ e)) (fun e _ => (hc _).le) (Finset.mem_univ 1)
  exact ⟨h1, (hc π).trans_le h1⟩

def mkL (Ω : ConfigurationMeasure k) (Ei : ∀ {m : ℕ}, (Fin m → Form k) → (Fin m → ℝ) → ℂ) (c : ∀ {m : ℕ}, (Fin m → Form k) → ℝ)
    (hEm : ∀ m (π : Fin m → Form k), Measurable (Ei π)) (hc : ∀ {m : ℕ} (π : Fin m → Form k), 0 < c π)
    (hB : ∀ m (π : Fin m → Form k) t, ‖Ei π t‖ ≤ c π)
    (hs : ∀ m (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) t, Ei (π ∘ e) (t ∘ e) = Ei π t) : ConfigurationMeasure k where
  ν := fun {m} π => ENNReal.ofReal (permSymmetrization c π) • Ω.ν π
  d := fun {m} π t => Ei π t * Ω.d π t / (permSymmetrization c π : ℂ)
  fin := fun m π => by
    haveI := (Ω.fin m π).1
    refine ⟨⟨?_⟩, ((hEm m π).mul (Ω.fin m π).2.1).div_const _, fun t => ?_⟩
    · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    · obtain ⟨h1, h2⟩ := le_permSymmetrization_and_pos c hc π
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2, div_le_one h2]
      calc ‖Ei π t‖ * ‖Ω.d π t‖ ≤ c π * 1 :=
            mul_le_mul (hB m π t) ((Ω.fin m π).2.2 t) (norm_nonneg _) (hc π).le
        _ ≤ _ := by rw [mul_one]; exact h1
  sym := fun m π e => by
    refine ⟨?_, fun t => ?_⟩
    · show ENNReal.ofReal (permSymmetrization c (π ∘ e)) • Ω.ν (π ∘ e) = (ENNReal.ofReal (permSymmetrization c π) • Ω.ν π).map _
      rw [permSymmetrization_perm c π e, (Ω.sym m π e).1, Measure.map_smul]
      all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim | (apply MeasureTheory.MemLp.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim))
    · show Ei (π ∘ e) (t ∘ e) * Ω.d (π ∘ e) (t ∘ e) / (permSymmetrization c (π ∘ e) : ℂ) = Ei π t * Ω.d π t / (permSymmetrization c π : ℂ)
      rw [permSymmetrization_perm c π e, (Ω.sym m π e).2 t, hs m π e t]

section
variable (Ω : ConfigurationMeasure k) (Ei : ∀ {m : ℕ}, (Fin m → Form k) → (Fin m → ℝ) → ℂ) (c : ∀ {m : ℕ}, (Fin m → Form k) → ℝ)
    (hEm : ∀ m (π : Fin m → Form k), Measurable (Ei π)) (hc : ∀ {m : ℕ} (π : Fin m → Form k), 0 < c π)
    (hB : ∀ m (π : Fin m → Form k) t, ‖Ei π t‖ ≤ c π)
    (hs : ∀ m (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) t, Ei (π ∘ e) (t ∘ e) = Ei π t)

lemma mkL_int {m : ℕ} (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ) :
    ∫ t, F t * (mkL Ω Ei c hEm hc hB hs).d π t ∂(mkL Ω Ei c hEm hc hB hs).ν π =
      ∫ t, F t * (Ei π t * Ω.d π t) ∂Ω.ν π := by
  show ∫ t, F t * (Ei π t * Ω.d π t / (permSymmetrization c π : ℂ)) ∂(ENNReal.ofReal (permSymmetrization c π) • Ω.ν π) = _
  have h2 := (le_permSymmetrization_and_pos c hc π).2
  rw [integral_smul_measure, ENNReal.toReal_ofReal h2.le]
  have e : (fun t => F t * (Ei π t * Ω.d π t / (permSymmetrization c π : ℂ))) = fun t => F t * (Ei π t * Ω.d π t) / (permSymmetrization c π : ℂ) := by
    funext t; ring
  rw [e, integral_div, Complex.real_smul, mul_div_cancel₀ _ (by exact_mod_cast h2.ne')]

lemma mkL_lint {m : ℕ} (π : Fin m → Form k) (h : (Fin m → ℝ) → ℝ) (h0 : ∀ t, 0 ≤ h t) :
    ∫⁻ t, ENNReal.ofReal (h t * ‖(mkL Ω Ei c hEm hc hB hs).d π t‖) ∂(mkL Ω Ei c hEm hc hB hs).ν π =
      ∫⁻ t, ENNReal.ofReal (h t * (‖Ei π t‖ * ‖Ω.d π t‖)) ∂Ω.ν π := by
  show ∫⁻ t, ENNReal.ofReal (h t * ‖Ei π t * Ω.d π t / (permSymmetrization c π : ℂ)‖) ∂(ENNReal.ofReal (permSymmetrization c π) • Ω.ν π) = _
  have h2 := (le_permSymmetrization_and_pos c hc π).2
  rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext t
  rw [← ENNReal.ofReal_mul h2.le]
  congr 1
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
  field_simp
end

end ArtinGaloisProofs.GeometricSideMeanSymmetry
