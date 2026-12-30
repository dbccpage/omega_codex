import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4
variable {k : Fld} [NumberField k] [IsCMField k]

def rep {α : Type} (l : List α) (N : ℕ) : List α := (List.replicate N l).flatten

theorem rep_length {α : Type} (l : List α) (N : ℕ) : (rep l N).length = N * l.length := by
  unfold rep
  induction N with
  | zero => simp
  | succ N ih => simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih]; ring

theorem capelliWord_replicate (S : RamanujanSelberg.RealIsobaricSum k) (l : List (InfinitePlace k × Bool × ℂ)) (N : ℕ) :
    capelliEigenvalueProduct S (rep l N) = capelliEigenvalueProduct S l ^ N := by
  unfold capelliEigenvalueProduct rep
  induction N with
  | zero => simp
  | succ N ih => rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih, pow_succ']

theorem comb {α : Type} [MeasurableSpace α] (ν : Measure α) (d : α → ℂ) (hd : Measurable d) {n : ℕ}
    (W : α → ℝ≥0∞) (A : ℝ) (hA : 0 ≤ A) (fi : Fin n → α → ℝ≥0∞) (hfi : ∀ i, Measurable (fi i)) (b : Fin n → ℝ)
    (hint : ∀ i, ∫⁻ x, fi i x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (b i))
    (hpt : ∀ᵐ x ∂ν, d x ≠ 0 → ∃ v : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧ W x ≤ ENNReal.ofReal (A * ∑ i, v i) ∧
      ∀ i, ENNReal.ofReal (v i) ≤ fi i x) :
    ∃ f : α → ℝ≥0∞, Measurable f ∧ (∀ᵐ x ∂ν, W x ≤ f x) ∧
      ∫⁻ x, f x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (A * ∑ i, max (b i) 0) := by
  have hms : MeasurableSet {x | d x = 0} := hd (measurableSet_singleton 0)
  have hmd : Measurable fun x => (‖d x‖₊ : ℝ≥0∞) := hd.nnnorm.coe_nnreal_ennreal
  let f : α → ℝ≥0∞ := fun x => if d x = 0 then ⊤ else ENNReal.ofReal A * ∑ i, fi i x
  have hsm : Measurable fun x => ∑ i, fi i x := Finset.measurable_sum _ fun i _ => hfi i
  refine ⟨f, Measurable.ite hms measurable_const (hsm.const_mul _), ?_, ?_⟩
  · filter_upwards [hpt] with x hx
    by_cases h0 : d x = 0
    · simp [f, h0]
    · obtain ⟨v, hv0, hW, hv⟩ := hx h0
      simp only [f, h0, if_false]
      refine hW.trans ?_
      rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_sum_of_nonneg fun i _ => hv0 i]
      gcongr with i
      exact hv i
  · have e : ∀ x, f x * ‖d x‖₊ = ENNReal.ofReal A * ∑ i, fi i x * ‖d x‖₊ := by
      intro x
      by_cases h0 : d x = 0
      · simp [f, h0]
      · simp only [f, h0, if_false]
        rw [mul_assoc, Finset.sum_mul]
    simp_rw [e]
    have hm : ∀ i, Measurable fun x => fi i x * (‖d x‖₊ : ℝ≥0∞) := fun i => (hfi i).mul hmd
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i), lintegral_finset_sum _ fun i _ => hm i]
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _]
    gcongr with i
    exact (hint i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end ArtinGaloisProofs.a12_l4n
