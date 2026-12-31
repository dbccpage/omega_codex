import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

lemma integrable_of_measurable_abs_le {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m] {f : α → ℝ}
    (hf : Measurable f) (M : ℝ) (hM : ∀ a, |f a| ≤ M) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs]; exact hM a)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma minkowski_integral_l2 (a : X × Y → ℝ) (ha : Measurable a) (h0 : ∀ z, 0 ≤ a z) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, a z ≤ M) :
    ∫ y, (∫ x, a (x, y) ∂μ) ^ 2 ∂ν ≤ (∫ x, Real.sqrt (∫ y, a (x, y) ^ 2 ∂ν) ∂μ) ^ 2 := by
  have hax : ∀ y, Measurable fun x => a (x, y) := fun y => ha.comp (measurable_id.prodMk measurable_const)
  have hay : ∀ x, Measurable fun y => a (x, y) := fun x => ha.comp (measurable_const.prodMk measurable_id)
  set c : (X × X) × Y → ℝ := fun q => a (q.1.1, q.2) * a (q.1.2, q.2)
  have hc : Measurable c :=
    (ha.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (ha.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hcb : ∀ q, |c q| ≤ M * M := fun q => by
    rw [abs_of_nonneg (mul_nonneg (h0 _) (h0 _))]
    exact mul_le_mul (hM _) (hM _) (h0 _) hM0
  have e1 : ∀ y, (∫ x, a (x, y) ∂μ) ^ 2 = ∫ p, c (p, y) ∂(μ.prod μ) := fun y => by
    rw [sq, ← integral_prod_mul (fun x => a (x, y)) (fun x => a (x, y))]
  simp only [e1]
  have hsw : ∫ y, ∫ p, c (p, y) ∂(μ.prod μ) ∂ν = ∫ p, ∫ y, c (p, y) ∂ν ∂(μ.prod μ) := by
    have hi : Integrable (Function.uncurry fun y p => c (p, y)) (ν.prod (μ.prod μ)) :=
      integrable_of_measurable_abs_le _ (hc.comp (measurable_snd.prodMk measurable_fst)) (M * M) fun q => hcb _
    exact integral_integral_swap hi
  rw [hsw]
  set φ : X → ℝ := fun x => Real.sqrt (∫ y, a (x, y) ^ 2 ∂ν)
  have hφm : Measurable φ := by
    have : Measurable fun x => ∫ y, a (x, y) ^ 2 ∂ν :=
      ((ha.pow_const 2).stronglyMeasurable.integral_prod_right').measurable
    exact this.sqrt
  have hφb : ∀ x, |φ x| ≤ M := fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨hM0, ?_⟩
    calc ∫ y, a (x, y) ^ 2 ∂ν ≤ ∫ _y, M ^ 2 ∂ν :=
          integral_mono (integrable_of_measurable_abs_le _ ((hay x).pow_const 2) (M ^ 2) fun y => by
              rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (h0 _) (hM _) 2)
            (integrable_const _) fun y => pow_le_pow_left₀ (h0 _) (hM _) 2
      _ = M ^ 2 := by simp
  have hCS : ∀ p : X × X, ∫ y, c (p, y) ∂ν ≤ φ p.1 * φ p.2 := fun p => by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun y => h0 (p.1, y)) (Filter.Eventually.of_forall fun y => h0 (p.2, y))
      (MemLp.of_bound (hay p.1).aestronglyMeasurable M (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hM _))
      (MemLp.of_bound (hay p.2).aestronglyMeasurable M (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hM _))
    have e : ∀ x, (∫ y, a (x, y) ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) = φ x := fun x => by
      simp only [φ, Real.sqrt_eq_rpow, Real.rpow_two]
    rw [e, e] at h
    exact h
  have hφφ : Integrable (fun p : X × X => φ p.1 * φ p.2) (μ.prod μ) :=
    integrable_of_measurable_abs_le _ ((hφm.comp measurable_fst).mul (hφm.comp measurable_snd)) (M * M) fun p => by
      rw [abs_mul]; exact mul_le_mul (hφb _) (hφb _) (abs_nonneg _) hM0
  have hin : Integrable (fun p : X × X => ∫ y, c (p, y) ∂ν) (μ.prod μ) := by
    refine integrable_of_measurable_abs_le _ ((hc.stronglyMeasurable.integral_prod_right').measurable) (M * M) fun p => ?_
    rw [abs_of_nonneg (integral_nonneg fun y => mul_nonneg (h0 _) (h0 _))]
    calc ∫ y, c (p, y) ∂ν ≤ ∫ _y, M * M ∂ν :=
          integral_mono (integrable_of_measurable_abs_le _ (hc.comp (measurable_const.prodMk measurable_id)) (M * M) fun y => hcb _)
            (integrable_const _) fun y => le_of_abs_le (hcb _)
      _ = M * M := by simp
  calc ∫ p, ∫ y, c (p, y) ∂ν ∂(μ.prod μ) ≤ ∫ p : X × X, φ p.1 * φ p.2 ∂(μ.prod μ) :=
        integral_mono hin hφφ hCS
    _ = (∫ x, φ x ∂μ) ^ 2 := by rw [integral_prod_mul φ φ, sq]
end ArtinGaloisProofs.FourthMomentBound
