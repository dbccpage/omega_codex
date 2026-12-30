import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open MeasureTheory Set Filter Real

structure Small (K e δ m : ℝ) : Prop where
  one_le : 1 ≤ K
  e_pos : 0 < e
  pos : 0 < δ
  mul_le : K * e ≤ 1
  thin : δ * m ≤ e ^ 6
  log_le : K * (1 + log δ⁻¹) ≤ e⁻¹
  le : e⁻¹ ≤ m

namespace Small
variable {K C e δ m : ℝ} (h : Small K e δ m)
include h

theorem le_inv : K ≤ e⁻¹ := by rw [← one_div, le_div_iff₀ h.e_pos]; exact h.mul_le

theorem one_le_m : 1 ≤ m := h.one_le.trans (h.le_inv.trans h.le)

theorem e_le : e ≤ 1 := by nlinarith [h.mul_le, h.one_le, h.e_pos]

theorem pow_le (l : C ≤ K) {i j : ℕ} (k : i < j := by norm_num) : C * e ^ j ≤ e ^ i := by
  have p := h.e_pos
  calc _ ≤ K * e ^ (i + 1) := mul_le_mul l (pow_le_pow_of_le_one p.le h.e_le k) (by positivity) (by linarith [h.one_le])
    _ ≤ _ := by rw [pow_succ]; nlinarith [h.mul_le, pow_pos p i]

theorem mul_m_le (l : C ≤ K) {i : ℕ} (k : i < 6 := by norm_num) : C * (δ * m) ≤ e ^ i :=
  (mul_le_mul l h.thin (by nlinarith [h.pos, h.one_le_m]) (by linarith [h.one_le])).trans (h.pow_le le_rfl k)

theorem δ_le (l : C ≤ K) {i : ℕ} (k : i < 6 := by norm_num) : C * δ ≤ e ^ i :=
  (mul_le_mul l (le_mul_of_one_le_right h.pos.le h.one_le_m) h.pos.le (by linarith [h.one_le])).trans (h.mul_m_le le_rfl k)

theorem mem : δ ∈ Ioc 0 1 := ⟨h.pos, by simpa using h.δ_le (i := 0) h.one_le⟩

theorem log_nonneg : 0 ≤ log δ⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 h.mem)

theorem mul_log_le (l : C ≤ K) : C * (1 + log δ⁻¹) ≤ e⁻¹ := (mul_le_mul_of_nonneg_right l (by linarith [h.log_nonneg])).trans h.log_le

theorem log_le_m : log δ⁻¹ ≤ m := by linarith [h.mul_log_le h.one_le, h.le]

end Small

theorem abs_sub_le_of_integrals {r u : ℝ → ℝ} {μ y E l : ℝ} (ar : Antitone r) (au : Antitone u) (ru : r ≤ u) (yu : ∀ t, y ≤ u t)
    (iu : ∫ t in -μ..0, u t ≤ μ * y + E) (ir : μ * y - E ≤ ∫ t in -μ..0, r t) (p : 0 < l) (k : 2 * l ≤ μ) : |r (-l) - y| * l ≤ 2 * E := by
  have a : -μ ≤ -l := by linarith
  have b : -l ≤ 0 := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := -l) au.intervalIntegrable au.intervalIntegrable] at iu
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := -l) ar.intervalIntegrable ar.intervalIntegrable] at ir
  have h₁ := intervalIntegral.integral_mono (μ := volume) a ar.intervalIntegrable au.intervalIntegrable ru
  have h₂ := intervalIntegral.integral_mono (μ := volume) b (intervalIntegrable_const (c := y)) au.intervalIntegrable yu
  have h₃ := intervalIntegral.integral_mono_on (μ := volume) b ar.intervalIntegrable intervalIntegrable_const fun _ m => ar m.1
  have h₄ := intervalIntegral.integral_mono_on (μ := volume) a intervalIntegrable_const ar.intervalIntegrable fun _ m => ar m.2
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h₂ h₃ h₄
  rcases abs_cases (r (-l) - y) with ⟨e, s⟩ | ⟨e, s⟩ <;> rw [e] <;> nlinarith

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ} (h : ∀ᵐ x ∂ν, x ∈ Icc (-μ) 0)
include h

theorem integral_tails : ∫ t in -μ..0, ν.real (Ici t) = (∫ x, x ∂ν) + μ := by
  have i : Integrable (fun x => x) ν := .of_mem_Icc _ _ aemeasurable_id h
  obtain ⟨x, m⟩ := h.exists
  have := (i.fun_add (integrable_const μ)).integral_eq_integral_Ioc_meas_le (M := μ) (h.mono fun _ m => by dsimp; linarith [m.1])
    (h.mono fun _ m => by dsimp; linarith [m.2])
  rw [integral_add i (integrable_const μ), ← intervalIntegral.integral_of_le (by linarith [m.1, m.2])] at this
  simp only [← sub_le_iff_le_add, integral_const, probReal_univ, one_smul] at this
  simpa using (this.trans (intervalIntegral.integral_comp_sub_right (fun t => ν.real (Ici t)) μ)).symm

theorem integral_max_sub {a b : ℝ} (l : a ≤ b) :
    (∫ x, max (b + x) 0 ∂ν) - ∫ x, max (a + x) 0 ∂ν ∈ Icc (ν.real (Ici (-a)) * (b - a)) (ν.real (Ici (-b)) * (b - a)) := by
  have i (c : ℝ) : Integrable (fun x => max (c + x) 0) ν := ((integrable_const c).add (.of_mem_Icc _ _ aemeasurable_id h)).pos_part
  have j (c : ℝ) := (integrable_const (μ := ν) (b - a)).indicator (measurableSet_Ici (a := c))
  simp only [← integral_sub (i b) (i a), ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici]
  exact ⟨integral_mono (j _) ((i b).sub (i a)) fun x => by simp only [indicator]; grind,
    integral_mono ((i b).sub (i a)) (j _) fun x => by simp only [indicator]; grind⟩

end FiniteCoverTheory.Generic.Prime
