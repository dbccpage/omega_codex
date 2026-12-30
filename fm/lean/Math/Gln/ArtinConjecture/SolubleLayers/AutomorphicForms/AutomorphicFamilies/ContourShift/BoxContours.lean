import Mathlib
noncomputable section
namespace ArtinSoluble.X.Fr.CommonShift
open MeasureTheory Complex Set Metric
variable {m : ℕ} {B σ y ε : ℝ}

def ln (x : ℝ) (t : Fin m → ℝ) (a : Fin m) : ℂ := x + t a * I
variable (m B) in
def box : Set (Fin m → ℝ) := univ.pi fun _ => Icc (-B) B

theorem mem_box {t} : t ∈ box m B ↔ ∀ a, |t a| ≤ B := by simp only [box, mem_univ_pi, mem_Icc, abs_le]

theorem compact_box : IsCompact (box m B) := isCompact_univ_pi fun _ => isCompact_Icc

theorem diag {G : (Fin m → ℝ) → ℂ} (h : Integrable G) (a : Fin m) :
    Integrable (fun t : Fin m → ℝ => (Icc 0 1).indicator (fun _ => 1) (t a) * ∫ u : ℝ, G (t + fun _ => u)) ∧
    ∫ t : Fin m → ℝ, (Icc 0 1).indicator (fun _ => 1) (t a) * ∫ u : ℝ, G (t + fun _ => u) = ∫ t, G t := by
  have one : ∫ u : ℝ, (Icc 0 1).indicator (fun _ => (1 : ℂ)) u = 1 := by simp [integral_indicator measurableSet_Icc]
  have me : Measurable ((Icc (0 : ℝ) 1).indicator fun _ => (1 : ℂ)) := measurable_const.indicator measurableSet_Icc
  generalize ((Icc (0 : ℝ) 1).indicator fun _ => (1 : ℂ)) = w at *
  have iw : Integrable w := .of_integral_ne_zero (ne_zero_of_eq_one one)
  have i1 : Integrable (fun z : (Fin m → ℝ) × ℝ => w (z.1 a - z.2) * G z.1) (volume.prod volume) := by
    refine (integrable_prod_iff (AEStronglyMeasurable.mul (f := fun z : (Fin m → ℝ) × ℝ => w (z.1 a - z.2))
      (Measurable.aestronglyMeasurable (by fun_prop)) h.1.comp_fst)).2 ⟨.of_forall fun t => (iw.comp_sub_left (t a)).mul_const (G t), ?_⟩
    simp only [Pi.mul_apply, norm_mul, integral_mul_const, integral_sub_left_eq_self (‖w ·‖)]
    exact h.norm.const_mul _
  have i2 : Integrable (fun z : ℝ × (Fin m → ℝ) => w (z.2 a) * G (z.2 + fun _ => z.1)) (volume.prod volume) := by
    simpa [Function.comp_def] using ((MeasurePreserving.id volume).skew_product (g := fun (u : ℝ) (t : Fin m → ℝ) => t + fun _ => u) (by fun_prop)
      (.of_forall fun u => map_add_right_eq_self volume _)).integrable_comp_of_integrable i1.swap
  simp only [← integral_const_mul]
  refine ⟨i2.integral_prod_right, ?_⟩
  calc _ = ∫ u : ℝ, ∫ t : Fin m → ℝ, w (t a) * G (t + fun _ => u) := integral_integral_swap i2.swap
    _ = ∫ u : ℝ, ∫ t : Fin m → ℝ, w (t a - u) * G t := congrArg _ (funext fun u => by
      simpa using integral_add_right_eq_self (μ := volume) (fun t : Fin m → ℝ => w (t a - u) * G t) fun _ => u)
    _ = ∫ t : Fin m → ℝ, ∫ u : ℝ, w (t a - u) * G t := integral_integral_swap i1.swap
    _ = _ := by simp only [integral_mul_const, integral_sub_left_eq_self w, one, one_mul]

variable {F : (Fin m → ℂ) → ℂ} (le : σ ≤ y) (e0 : 0 ≤ ε) (hol : ∀ x ∈ Icc σ y, ∀ t ∈ box m B, DifferentiableAt ℂ F (ln x t))
  (edge : ∀ x ∈ Icc σ y, ∀ t ∈ box m B, ∀ a, |t a| = |B| → ‖F (ln x t)‖ ≤ ε)
include le e0 hol edge

theorem line_le [Nonempty (Fin m)] (t : Fin m → ℝ) : ‖(∫ u : ℝ, (box m B).indicator (fun t => F (ln σ t)) (t + fun _ => u)) -
    ∫ u : ℝ, (box m B).indicator (fun t => F (ln y t)) (t + fun _ => u)‖ ≤ 2 * (ε * |y - σ|) := by
  classical
  obtain ⟨a, ha⟩ := Finite.exists_min t
  obtain ⟨b, hb⟩ := Finite.exists_max t
  have mem (u : ℝ) : (t + fun _ => u) ∈ box m B ↔ u ∈ Icc (-B - t a) (B - t b) := by
    simp only [mem_box, abs_le, Pi.add_apply]
    exact ⟨fun h => ⟨by linarith [h a], by linarith [h b]⟩, fun h c => ⟨by linarith [h.1, ha c], by linarith [h.2, hb c]⟩⟩
  have e (x) : ∫ u : ℝ, (box m B).indicator (fun t => F (ln x t)) (t + fun _ => u) = ∫ u in Icc (-B - t a) (B - t b), F (ln x (t + fun _ => u)) := by
    simp only [← integral_indicator measurableSet_Icc, indicator_apply, mem]
  rw [e, e]
  obtain lt | l := lt_or_ge (B - t b) (-B - t a)
  · rw [Icc_eq_empty_of_lt lt, setIntegral_empty, setIntegral_empty, sub_self, norm_zero]; positivity
  have eq (x u : ℝ) : (fun c => x + u * I + t c * I) = ln x (t + fun _ => u) := funext fun c => by simp [ln]; ring
  have C := integral_boundary_rect_eq_zero_of_differentiableOn (fun z => F fun c => z + t c * I) ⟨σ, -B - t a⟩ ⟨y, B - t b⟩ fun z h => by
    have := hol z.re ((uIcc_of_le le).le h.1) _ ((mem z.im).2 ((uIcc_of_le l).le h.2))
    rw [← eq, re_add_im] at this
    exact (this.comp z (f := fun z c => z + t c * I) (by fun_prop)).differentiableWithinAt
  simp only [eq, smul_eq_mul] at C
  have hor (u hu c) (h : |t c + u| = |B|) := intervalIntegral.norm_integral_le_of_norm_le_const
    fun x hx => edge x ((uIcc_of_le le).le (uIoc_subset_uIcc hx)) _ ((mem u).2 hu) c h
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le l]
  rw [two_mul, ← one_mul ‖_‖, ← norm_I, ← norm_mul]
  refine le_of_eq_of_le (congrArg _ ?_) (norm_sub_le_of_le (hor _ ⟨le_rfl, l⟩ a (by simp)) (hor _ ⟨l, le_rfl⟩ b (by simp)))
  linear_combination -C

theorem box_le (B0 : 0 ≤ B) : ‖(∫ t in box m B, F (ln σ t)) - ∫ t in box m B, F (ln y t)‖ ≤ 2 * (ε * |y - σ|) * (2 * (2 * B + 1)) ^ m := by
  obtain _ | ne := isEmpty_or_nonempty (Fin m)
  · rw [Subsingleton.elim (ln σ) (ln (m := m) y), sub_self, norm_zero]; positivity
  obtain ⟨a⟩ := id ne
  have d (x hx) := diag ((ContinuousOn.integrableOn_compact (f := fun t => F (ln x t)) compact_box fun t h =>
    ((hol x hx t h).continuousAt.comp (Continuous.continuousAt (by unfold ln; fun_prop))).continuousWithinAt).integrable_indicator compact_box.measurableSet) a
  simp only [← integral_indicator compact_box.measurableSet]
  rw [← (d σ ⟨le_rfl, le⟩).2, ← (d y ⟨le, le_rfl⟩).2, ← integral_sub (d σ ⟨le_rfl, le⟩).1 (d y ⟨le, le_rfl⟩).1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : Fin m → ℝ) (2 * B + 1))]
  · refine (norm_setIntegral_le_of_norm_le_const (C := 2 * (ε * |y - σ|)) measure_closedBall_lt_top fun t _ => ?_).trans_eq ?_
    · rw [← mul_sub]
      exact (norm_mul_le_of_le ((norm_indicator_le_norm_self (fun _ => (1 : ℂ)) (t a)).trans norm_one.le) (line_le le e0 hol edge t)).trans (one_mul _).le
    · rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
  intro t n
  by_cases h : t a ∈ Icc 0 1
  · have no (u : ℝ) : (t + fun _ => u) ∉ box m B := fun k => n (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty _).2 fun b => by
      simp only [mem_box, Real.norm_eq_abs, abs_le, Pi.add_apply] at k ⊢
      constructor <;> linarith [k a, k b, h.1, h.2]))
    simp [no]
  · simp [indicator_of_notMem h]

end ArtinSoluble.X.Fr.CommonShift
