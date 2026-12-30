import Gln.ForMathlib.CatZeroCone.Opposite
import Gln.ForMathlib.ValuedLattice.RealFiltration.Sum

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace EuclideanCone

open IsSortingLattice

variable {X : Type*} [CatZeroCone X] [Lattice X] [IsSortingLattice X] {x x' : X}

theorem monotone_inner_sub (le : x ≤ x') : Monotone fun z => ⟪z, x'⟫ - ⟪z, x⟫ :=
  fun z z' hz => by
    have sorted : dist z x ^ 2 + dist z' x' ^ 2 ≤ dist z x' ^ 2 + dist z' x ^ 2 := by
      simpa [hz, le] using sort z x' z' x
    simp only [dist_sq_eq] at sorted
    linarith

theorem norm_inf_le (x y : X) : ‖x ⊓ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [inf_idem, norm_def] using dist_inf_le x 0 y 0

theorem norm_sup_le (x y : X) : ‖x ⊔ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [sup_idem, norm_def] using dist_sup_le x 0 y 0

end EuclideanCone

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] (x y : RealFiltration L) (S T : L)

theorem inner_indicator_indicator : ⟪indicator S, indicator T⟫ = val (S ⊓ T) := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_indicator, val_bot]

theorem dist_indicator_indicator : dist (indicator S) (indicator T) = √(dist S T) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := indicator S)), EuclideanCone.dist_sq_eq]
  simp only [← inner_self, inner_indicator_indicator, inf_idem, dist_eq_val_add_sub S T]

theorem mean_indicator : (indicator S).mean = val S := by simp [mean, lovasz_indicator, val_bot]

theorem continuous_indicator : Continuous (indicator : L → RealFiltration L) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_indicator_indicator]
  fun_prop

@[fun_prop] theorem continuous_inner_indicator : Continuous fun S : L => ⟪indicator S, x⟫ :=
  continuous_indicator.coneInner continuous_const

theorem norm_const (c : ℝ) : ‖(const c : RealFiltration L)‖ = |c| * √(mass L) :=
  (dist_comm ..).trans (dist_translate 0 c)

theorem dist_translate_translate (c : ℝ) : dist (x.translate c) (y.translate c) = dist x y := by
  simpa using dist_translate_sq x y c c

variable {x} in
theorem IsBounded.norm_le {R : ℝ} (h : x.IsBounded R) (hR : 0 ≤ R) : ‖x‖ ≤ R * √(mass L) :=
  h.dist_le hR

theorem inner_sub_inner_eq_lovasz (y' : RealFiltration L) :
    ⟪x, y⟫ - ⟪x, y'⟫ = lovasz (fun S => ⟪indicator S, y⟫ - ⟪indicator S, y'⟫) x := by
  simp only [inner_eq_lovasz x, lovasz, ← integral_sub,
    integrable_layerCakeIntegrand_inner_indicator]
  simp only [layerCakeIntegrand, sub_sub_sub_comm ⟪indicator (x.step _), y⟫ ⟪_, y⟫]

theorem indicator_mono : Monotone (indicator : L → RealFiltration L) := fun _ _ le a => by
  simp only [step_indicator]
  split_ifs <;> simp [le]

theorem mul_sub_le_inner_indicator_sub {x : RealFiltration L} {S T : L} {c : ℝ} (le : S ≤ T)
    (hT : T ≤ x.step c) :
    c * (val T - val S) ≤ ⟪indicator T, x⟫ - ⟪indicator S, x⟫ := by
  have cut {U} (hU : U ≤ x.step c) : ⟪x ⊓ const c, indicator U⟫ = c * val U := by
    have steps (a) : U ⊓ (x ⊓ const c).step a = U ⊓ (const c).step a := by
      by_cases ha : a ≤ c <;> simp [step_inf, step_const, ha, hU.trans (x.antitone_step _)]
    calc _ = ⟪indicator U, const c⟫ := by
          simp only [inner_comm _ (indicator U), inner_indicator_eq_lovasz_val_inf, lovasz,
            layerCakeIntegrand, steps]
      _ = _ := by rw [inner_const_right, mean_indicator]
  simpa only [cut hT, cut (le.trans hT), inner_comm x, mul_sub] using
    monotone_inner_sub (indicator_mono le) (inf_le_left : x ⊓ const c ≤ x)

variable {x y} in
theorem inner_coneAdd_iff_forall_step {z : RealFiltration L} : ⟪x, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫ ↔ ∀ a,
    ⟪indicator (x.step a), y ∔ z⟫ = ⟪indicator (x.step a), y⟫ + ⟪indicator (x.step a), z⟫ := by
  let δ (w : RealFiltration L) := ⟪w, y ∔ z⟫ - (⟪w, y⟫ + ⟪w, z⟫)
  have ⟨integrable, defect⟩ : Integrable (fun a => δ (indicator (x.step a))) ∧
      δ x = ∫ a, δ (indicator (x.step a)) := by
    let f (u : RealFiltration L) := layerCakeIntegrand (⟪indicator ·, u⟫) x.step
    have layers : (fun a => δ (indicator (x.step a))) = f (y ∔ z) - (f y + f z) := by
      ext a
      simp only [δ, f, layerCakeIntegrand, Pi.sub_apply, Pi.add_apply]
      grind [inner_indicator_top, inner_indicator_bot, mean_coneAdd]
    rw [layers]
    simp only [δ, f, inner_eq_lovasz x, lovasz, integral_sub', integral_add', Integrable.sub,
      Integrable.add, integrable_layerCakeIntegrand_inner_indicator, and_self]
  suffices δ x = 0 ↔ ∀ a, δ (indicator (x.step a)) = 0 by simpa only [δ, sub_eq_zero]
  rw [defect, integral_eq_zero_iff_of_nonneg (fun _ => sub_nonneg.2 (inner_add_inner_le ..))
    integrable]
  have closed : IsClosed {S | δ (indicator S) = 0} :=
    isClosed_eq ((by fun_prop : Continuous δ).comp continuous_indicator) continuous_const
  exact ⟨fun h a => x.step_mem_of_ae closed (h.mono fun _ eq _ => eq), .of_forall⟩

end RealFiltration
