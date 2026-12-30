import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace TrapezoidIntegral

open Finset Filter Topology MeasureTheory

def tz (c r δ : ℝ) : C(UnitAddCircle, ℝ) :=
  ⟨fun z => max 0 (min 1 ((r - ‖z - (c : UnitAddCircle)‖) / δ)), by fun_prop⟩

lemma trapezoid_apply (c r δ : ℝ) (z : UnitAddCircle) :
    tz c r δ z = max 0 (min 1 ((r - ‖z - (c : UnitAddCircle)‖) / δ)) := rfl

lemma trapezoid_nonneg₂ (c r δ : ℝ) (z : UnitAddCircle) : 0 ≤ tz c r δ z := le_max_left _ _

lemma trapezoid_le_one₂ (c r δ : ℝ) (z : UnitAddCircle) : tz c r δ z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma norm_coe_sub_le (x c : ℝ) : ‖((x : UnitAddCircle) - (c : UnitAddCircle))‖ ≤ |x - ⌊x⌋ - c| := by
  have : ((x : UnitAddCircle) - (c : UnitAddCircle)) = (((x - ⌊x⌋ - c : ℝ)) : UnitAddCircle) := by
    have h0 : ((⌊x⌋ : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨⌊x⌋, by simp⟩
    rw [AddCircle.coe_sub, AddCircle.coe_sub, h0, sub_zero]
  rw [this]
  exact QuotientAddGroup.norm_mk_le_norm

lemma upper_trapezoid_eq_one {a s δ x : ℝ} (hδ : 0 < δ) (h1 : a ≤ Int.fract x) (h2 : Int.fract x < a + s) :
    tz (a + s / 2) (s / 2 + δ) δ (x : UnitAddCircle) = 1 := by
  have hn := norm_coe_sub_le x (a + s / 2)
  have hf : Int.fract x = x - ⌊x⌋ := rfl
  have hab : |x - ⌊x⌋ - (a + s / 2)| ≤ s / 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [trapezoid_apply]
  have : 1 ≤ (s / 2 + δ - ‖(x : UnitAddCircle) - ((a + s / 2 : ℝ) : UnitAddCircle)‖) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

lemma mem_interval_of_lower_trapezoid_pos {a s δ x : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hs : a + s ≤ 1)
    (hp : 0 < tz (a + s / 2) (s / 2) δ (x : UnitAddCircle)) :
    a ≤ Int.fract x ∧ Int.fract x < a + s := by
  rw [trapezoid_apply] at hp
  have hlt : ‖(x : UnitAddCircle) - ((a + s / 2 : ℝ) : UnitAddCircle)‖ < s / 2 := by
    by_contra hc
    replace hc := not_lt.mp hc
    have : (s / 2 - ‖(x : UnitAddCircle) - ((a + s / 2 : ℝ) : UnitAddCircle)‖) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have : max 0 (min 1 ((s / 2 - ‖(x : UnitAddCircle) - ((a + s / 2 : ℝ) : UnitAddCircle)‖) / δ)) = 0 :=
      max_eq_left ((min_le_right _ _).trans this)
    linarith
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hlt
  set y := x - (a + s / 2) with hy
  have hr := abs_lt.mp hlt
  have hfr : Int.fract x = x - round y := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [hr.1, hy], by linarith [hr.2, hy], round y, by ring⟩
  rw [hfr]; constructor <;> linarith [hr.1, hr.2, hy]

lemma integrable_trapezoid (c r δ : ℝ) : Integrable (fun z => tz c r δ z) (volume : Measure UnitAddCircle) :=
  (tz c r δ).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma real_closedBall (c ε : ℝ) (hε : 0 ≤ ε) :
    (volume : Measure UnitAddCircle).real (Metric.closedBall (c : UnitAddCircle) ε) = min 1 (2 * ε) := by
  rw [measureReal_def, AddCircle.volume_closedBall, ENNReal.toReal_ofReal]
  exact le_min zero_le_one (by linarith)

lemma integral_trapezoid_le (c R δ : ℝ) (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∫ z, tz c (R + δ) δ z ≤ 2 * (R + δ) := by
  have hind : Integrable ((Metric.closedBall (c : UnitAddCircle) (R + δ)).indicator 1)
      (volume : Measure UnitAddCircle) :=
    (integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet
  have hle : ∫ z, tz c (R + δ) δ z ≤ ∫ z, (Metric.closedBall (c : UnitAddCircle) (R + δ)).indicator 1 z :=
    integral_mono (integrable_trapezoid c (R + δ) δ) hind fun z => by
      by_cases hz : z ∈ Metric.closedBall (c : UnitAddCircle) (R + δ)
      · rw [Set.indicator_of_mem hz]; exact trapezoid_le_one₂ _ _ _ _
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
        rw [trapezoid_apply]
        have : (R + δ - ‖z - (c : UnitAddCircle)‖) / δ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
        exact le_of_eq (max_eq_left ((min_le_right _ _).trans this))
  rw [integral_indicator_one Metric.isClosed_closedBall.measurableSet,
    real_closedBall c (R + δ) (by linarith)] at hle
  exact hle.trans (min_le_right _ _)

lemma le_integral_trapezoid (c R δ : ℝ) (hδ : 0 < δ) (hRδ : δ ≤ R) (h2R : 2 * R ≤ 1) :
    2 * (R - δ) ≤ ∫ z, tz c R δ z := by
  have hind : Integrable ((Metric.closedBall (c : UnitAddCircle) (R - δ)).indicator 1)
      (volume : Measure UnitAddCircle) :=
    (integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet
  have hle : ∫ z, (Metric.closedBall (c : UnitAddCircle) (R - δ)).indicator 1 z ≤ ∫ z, tz c R δ z :=
    integral_mono hind (integrable_trapezoid c R δ) fun z => by
      by_cases hz : z ∈ Metric.closedBall (c : UnitAddCircle) (R - δ)
      · rw [Set.indicator_of_mem hz]
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        rw [trapezoid_apply]
        have : 1 ≤ (R - ‖z - (c : UnitAddCircle)‖) / δ := by
          rw [le_div_iff₀ hδ]; linarith
        rw [min_eq_left this, max_eq_right zero_le_one]; rfl
      · rw [Set.indicator_of_notMem hz]; exact trapezoid_nonneg₂ _ _ _ _
  rw [integral_indicator_one Metric.isClosed_closedBall.measurableSet,
    real_closedBall c (R - δ) (by linarith)] at hle
  rwa [min_eq_right (by linarith)] at hle

end TrapezoidIntegral
end G
end PadicSections
