import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
open MeasureTheory BoundedContinuousFunction
noncomputable section
namespace ArtinGaloisProofs.CommutingSpectralTheorem

def IsBoundedMeasurableFun {X : Type} [MeasurableSpace X] (m : X → ℂ) : Prop := Measurable m ∧ ∃ B, ∀ x, ‖m x‖ ≤ B

variable {X V : Type} [MeasurableSpace X]

def E (μ : V → Measure X) (L : List (ℂ × (X → ℂ) × V)) (f : X → ℂ) : ℂ :=
  (L.map fun t => t.1 * ∫ x, t.2.1 x * f x ∂μ t.2.2).sum

theorem IsBoundedMeasurableFun.mul {f g : X → ℂ} (hf : IsBoundedMeasurableFun f) (hg : IsBoundedMeasurableFun g) : IsBoundedMeasurableFun (f * g) := by
  obtain ⟨B, hB⟩ := hf.2; obtain ⟨C, hC⟩ := hg.2
  refine ⟨hf.1.mul hg.1, B * C, fun x => ?_⟩
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hB x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))

theorem IsBoundedMeasurableFun.integrable {f : X → ℂ} (hf : IsBoundedMeasurableFun f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨B, hB⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

theorem isBoundedMeasurableFun_boundedContinuous [TopologicalSpace X] [OpensMeasurableSpace X] (g : X →ᵇ ℂ) : IsBoundedMeasurableFun (⇑g) :=
  ⟨g.continuous.measurable, ‖g‖, fun x => g.norm_coe_le_norm x⟩

theorem E_bound (μ : V → Measure X) [∀ v, IsFiniteMeasure (μ v)]
    (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℂ) (hf : IsBoundedMeasurableFun f) :
    ∀ L : List (ℂ × (X → ℂ) × V), (∀ t ∈ L, IsBoundedMeasurableFun t.2.1) → (∀ t ∈ L, μ t.2.2 ≤ ν) →
    ∃ K : ℝ, ∀ g : X → ℂ, IsBoundedMeasurableFun g → ‖E μ L f - E μ L g‖ ≤ K * ∫ x, ‖f x - g x‖ ∂ν := by
  intro L
  induction L with
  | nil => intro _ _; exact ⟨0, fun g _ => by simp [E]⟩
  | cons t L ih =>
    intro hL hle
    obtain ⟨K, hK⟩ := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
      (fun s hs => hle s (List.mem_cons_of_mem _ hs))
    have ht := hL t List.mem_cons_self
    have htle := hle t List.mem_cons_self
    obtain ⟨B0, hB1⟩ := ht.2
    obtain ⟨B, hB, hB0⟩ : ∃ B : ℝ, (∀ x, ‖t.2.1 x‖ ≤ B) ∧ 0 ≤ B :=
      ⟨max B0 0, fun x => (hB1 x).trans (le_max_left _ _), le_max_right _ _⟩
    refine ⟨K + ‖t.1‖ * B, fun g hg => ?_⟩
    have hfg : IsBoundedMeasurableFun (fun x => f x - g x) := by
      obtain ⟨C, hC⟩ := hf.2; obtain ⟨D, hD⟩ := hg.2
      exact ⟨hf.1.sub hg.1, C + D, fun x => (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩
    have i1 : Integrable (fun x => t.2.1 x * f x) (μ t.2.2) := (ht.mul hf).integrable _
    have i2 : Integrable (fun x => t.2.1 x * g x) (μ t.2.2) := (ht.mul hg).integrable _
    have i3 : Integrable (fun x => ‖f x - g x‖) ν := (hfg.integrable ν).norm
    have i4 : Integrable (fun x => ‖f x - g x‖) (μ t.2.2) := (hfg.integrable _).norm
    have step : ‖t.1 * ∫ x, t.2.1 x * f x ∂μ t.2.2 - t.1 * ∫ x, t.2.1 x * g x ∂μ t.2.2‖
        ≤ ‖t.1‖ * B * ∫ x, ‖f x - g x‖ ∂ν := by
      rw [← mul_sub, ← integral_sub i1 i2, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖∫ x, (t.2.1 x * f x - t.2.1 x * g x) ∂μ t.2.2‖
          ≤ ∫ x, B * ‖f x - g x‖ ∂μ t.2.2 := by
            refine norm_integral_le_of_norm_le (i4.const_mul B) (Filter.Eventually.of_forall fun x => ?_)
            rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
        _ = B * ∫ x, ‖f x - g x‖ ∂μ t.2.2 := integral_const_mul _ _
        _ ≤ B * ∫ x, ‖f x - g x‖ ∂ν :=
            mul_le_mul_of_nonneg_left (integral_mono_measure htle
              (Filter.Eventually.of_forall fun _ => norm_nonneg _) i3) hB0
    have e1 : E μ (t :: L) f - E μ (t :: L) g = (t.1 * ∫ x, t.2.1 x * f x ∂μ t.2.2 -
        t.1 * ∫ x, t.2.1 x * g x ∂μ t.2.2) + (E μ L f - E μ L g) := by
      simp only [E, List.map_cons, List.sum_cons]; ring
    rw [e1]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ ‖t.1‖ * B * ∫ x, ‖f x - g x‖ ∂ν + K * ∫ x, ‖f x - g x‖ ∂ν := add_le_add step (hK g hg)
      _ = (K + ‖t.1‖ * B) * ∫ x, ‖f x - g x‖ ∂ν := by ring


theorem sum_meas (μ : V → Measure X) [∀ v, IsFiniteMeasure (μ v)] :
    ∀ L : List (ℂ × (X → ℂ) × V), IsFiniteMeasure (L.map fun t => μ t.2.2).sum ∧
      ∀ t ∈ L, μ t.2.2 ≤ (L.map fun t => μ t.2.2).sum := by
  intro L
  induction L with
  | nil => exact ⟨by simp only [List.map_nil, List.sum_nil]; infer_instance, by simp⟩
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by infer_instance, fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left (h2 s hs)

theorem E_transfer0 [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    (μ : V → Measure X) [∀ v, IsFiniteMeasure (μ v)] (L : List (ℂ × (X → ℂ) × V))
    (hL : ∀ t ∈ L, IsBoundedMeasurableFun t.2.1) (h : ∀ g : X →ᵇ ℂ, E μ L g = 0) (f : X → ℂ) (hf : IsBoundedMeasurableFun f) :
    E μ L f = 0 := by
  obtain ⟨hfin, hle⟩ := sum_meas μ L
  set ν := (L.map fun t => μ t.2.2).sum
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨K, hK⟩ := E_bound μ ν f hf L hL hle
  have key : ∀ ε > 0, ‖E μ L f‖ ≤ max K 0 * ε := by
    intro ε hε
    obtain ⟨g, hg1, -⟩ := (hf.integrable ν).exists_boundedContinuous_integral_sub_le hε
    have h3 := hK g (isBoundedMeasurableFun_boundedContinuous g)
    rw [h g, sub_zero] at h3
    have hI : 0 ≤ ∫ x, ‖f x - g x‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
    calc ‖E μ L f‖ ≤ K * ∫ x, ‖f x - g x‖ ∂ν := h3
      _ ≤ max K 0 * ∫ x, ‖f x - g x‖ ∂ν := mul_le_mul_of_nonneg_right (le_max_left _ _) hI
      _ ≤ max K 0 * ε := mul_le_mul_of_nonneg_left hg1 (le_max_right _ _)
  by_contra hne
  have hp : 0 < ‖E μ L f‖ := norm_pos_iff.2 hne
  have hM : 0 ≤ max K 0 := le_max_right _ _
  have h4 := key (‖E μ L f‖ / (max K 0 + 1)) (by positivity)
  have h5 : max K 0 * (‖E μ L f‖ / (max K 0 + 1)) < ‖E μ L f‖ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

theorem E_append (μ : V → Measure X) (L L' : List (ℂ × (X → ℂ) × V)) (f : X → ℂ) :
    E μ (L ++ L') f = E μ L f + E μ L' f := by
  simp [E, List.map_append, List.sum_append]

theorem E_scale (μ : V → Measure X) (c : ℂ) (f : X → ℂ) :
    ∀ L : List (ℂ × (X → ℂ) × V), E μ (L.map fun t => (c * t.1, t.2)) f = c * E μ L f := by
  intro L
  induction L with
  | nil => simp [E]
  | cons t L ih => simp only [E] at ih ⊢; simp only [List.map_cons, List.sum_cons, List.map_map] at ih ⊢; rw [Function.comp_def] at ih ⊢; rw [ih]; ring

theorem E_transfer [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    (μ : V → Measure X) [∀ v, IsFiniteMeasure (μ v)] (L L' : List (ℂ × (X → ℂ) × V))
    (hL : ∀ t ∈ L, IsBoundedMeasurableFun t.2.1) (hL' : ∀ t ∈ L', IsBoundedMeasurableFun t.2.1)
    (h : ∀ g : X →ᵇ ℂ, E μ L g = E μ L' g) (f : X → ℂ) (hf : IsBoundedMeasurableFun f) : E μ L f = E μ L' f := by
  have := E_transfer0 μ (L ++ L'.map fun t => (-1 * t.1, t.2)) (by
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hL t ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht; exact hL' s hs)
    (fun g => by rw [E_append, E_scale, h g]; ring) f hf
  rw [E_append, E_scale] at this
  linear_combination this

theorem E_conj (μ : V → Measure X) (f : X → ℂ) :
    ∀ L : List (ℂ × (X → ℂ) × V), E μ (L.map fun t => (starRingEnd ℂ t.1,
      (fun x => starRingEnd ℂ (t.2.1 x)), t.2.2)) f = starRingEnd ℂ (E μ L (fun x => starRingEnd ℂ (f x))) := by
  intro L
  induction L with
  | nil => simp [E]
  | cons t L ih =>
    simp only [E] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.map_map, map_add, map_mul] at ih ⊢
    rw [Function.comp_def] at ih ⊢
    rw [ih, ← integral_conj]
    simp only [map_mul, Complex.conj_conj]

theorem E_add_f (μ : V → Measure X) [∀ v, IsFiniteMeasure (μ v)] (f f' : X → ℂ) (hf : IsBoundedMeasurableFun f) (hf' : IsBoundedMeasurableFun f') :
    ∀ L : List (ℂ × (X → ℂ) × V), (∀ t ∈ L, IsBoundedMeasurableFun t.2.1) → E μ L (f + f') = E μ L f + E μ L f' := by
  intro L
  induction L with
  | nil => intro _; simp [E]
  | cons t L ih =>
    intro hL
    have ht := hL t List.mem_cons_self
    have ih' := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
    simp only [E] at ih' ⊢
    simp only [List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    have i1 : Integrable (fun x => t.2.1 x * f x) (μ t.2.2) := (ht.mul hf).integrable _
    have i2 : Integrable (fun x => t.2.1 x * f' x) (μ t.2.2) := (ht.mul hf').integrable _
    simp only [Pi.add_apply, mul_add]
    rw [integral_add i1 i2]; ring

theorem E_smul_f (μ : V → Measure X) (c : ℂ) (f : X → ℂ) :
    ∀ L : List (ℂ × (X → ℂ) × V), E μ L (c • f) = c * E μ L f := by
  intro L
  induction L with
  | nil => simp [E]
  | cons t L ih =>
    simp only [E] at ih ⊢
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]; ring

theorem E_congr (μ : V → Measure X) (f f' : X → ℂ) (h : ∀ v, f =ᵐ[μ v] f') :
    ∀ L : List (ℂ × (X → ℂ) × V), E μ L f = E μ L f' := by
  intro L
  induction L with
  | nil => simp [E]
  | cons t L ih =>
    simp only [E] at ih ⊢
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, integral_congr_ae ((h t.2.2).mono fun x hx => show t.2.1 x * f x = t.2.1 x * f' x by rw [hx])]

end ArtinGaloisProofs.CommutingSpectralTheorem
