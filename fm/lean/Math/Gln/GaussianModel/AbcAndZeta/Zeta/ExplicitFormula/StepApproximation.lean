import Gln.ForMathlib.Analysis.Mellin.PrimePowerWeight
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.Integral
later_mathlib

open Set MeasureTheory Mellin ModP

noncomputable def windowLeftEnd (s : ℝ) (n t : ℕ) : ℝ := s + s / 8 * (t / (n - 1 : ℕ))

noncomputable def windowCount (q s : ℝ) (n : ℕ) : ℝ → ℕ :=
  ∑ t ∈ .range n, (Ioc (windowLeftEnd s n t) (q * windowLeftEnd s n t)).indicator 1

theorem measurable_windowCount (q s : ℝ) (n : ℕ) : Measurable (windowCount q s n) :=
  Finset.sum_induction _ _ (fun _ _ => .add) measurable_zero fun _ _ =>
    measurable_one.indicator measurableSet_Ioc

variable {q s s' μ : ℝ} {n n' j : ℕ}

theorem cast_windowCount (μ : ℝ) : windowCount q s n μ =
    ∑ t ∈ .range n, (Ioc (windowLeftEnd s n t) (q * windowLeftEnd s n t)).indicator
      (1 : ℝ → ℝ) μ := by
  simp [windowCount, indicator_apply]

theorem integrable_indicator_Ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

variable (q s n) in
noncomputable abbrev windowStack : DigitProfile := .ofCount _ (measurable_windowCount q s n)

variable (hq : 2 ≤ q) (hs : 0 < s)
include hs

theorem windowLeftEnd_mem (le : j ≤ n - 1) : windowLeftEnd s n j ∈ Icc s (9 / 8 * s) := by
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  grw [windowLeftEnd, le, div_self_le_one]
  linarith

theorem isIndicatorSum_windowCount : IsIndicatorSum q n (windowCount q s n) := by
  simpa using! IsIndicatorSum.sum (s := .range n) fun t _ =>
    IsIndicatorSum.zero.succ (q := q)
      (show 0 < windowLeftEnd s n t by unfold windowLeftEnd; positivity)

include hq

theorem support_windowCount : (windowCount q s n).support ⊆ Ioc s (2 * q * s) := fun μ ne => by
  obtain ⟨t, lt, lower, upper⟩ : ∃ t < n, windowLeftEnd s n t < μ ∧
      μ ≤ q * windowLeftEnd s n t := by
    simpa [windowCount, and_assoc] using ne
  obtain ⟨le, le'⟩ := windowLeftEnd_mem hs (Nat.le_sub_one_of_lt lt)
  exact ⟨le.trans_lt lower, by nlinarith⟩

theorem lebesgueWeight_windowCount (hn : 1 < n) :
    lebesgueWeight (windowStack q s n) = n * (17 / 16 * (q - 1) * s) := by
  let l := windowLeftEnd s n
  have length (t) : ∫ μ in Ioi 0, (Ioc (l t) (q * l t)).indicator 1 μ = (q - 1) * l t := by
    have pos : 0 < l t := by unfold l windowLeftEnd; positivity
    have subset : Ioc (l t) (q * l t) ⊆ Ioi 0 := fun μ mem => pos.trans mem.1
    simp [inter_eq_left.2 subset, sub_mul, pos, one_le_two.trans hq]
  have gauss : (∑ t ∈ .range n, t : ℕ) / (n - 1 : ℕ) = (n / 2 : ℝ) :=
    (div_eq_div_iff (mod_cast by omega) two_ne_zero).2 (mod_cast Finset.sum_range_id_mul_two n)
  calc _ = ∫ μ in Ioi 0, ∑ t ∈ .range n, (Ioc (l t) (q * l t)).indicator 1 μ := by
        simpa only [cast_windowCount] using!
          DigitProfile.lebesgueWeight_ofCount
            (isIndicatorSum_windowCount hs).isCompactlySupported_ofCount
    _ = (q - 1) * ∑ t ∈ .range n, l t := by
        rw [integral_finsetSum _ fun t _ => (integrable_indicator_Ioc ..).integrableOn,
          funext length, Finset.mul_sum]
    _ = (q - 1) * (n * s + s / 8 * (n / 2)) := by
        simp [l, windowLeftEnd, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← gauss]
    _ = _ := by ring

omit hq in
theorem lt_windowCount_iff (hn : n ≠ 1) (hq : 9 / 8 ≤ q) : letI d := s / 8 * (j / (n - 1 : ℕ))
    j < windowCount q s n μ ↔ j < n ∧ μ ∈ Ioc (s + d) (q * (9 / 8 * s - d)) := by
  let l := windowLeftEnd s n
  let J (i : ℕ) := Ioc (l i) (q * l (n - 1 - i))
  have mono : Monotone l := fun _ _ le => by unfold l windowLeftEnd; gcongr
  have right {i i'} (le : i ≤ i') : q * l i ≤ q * l i' := by grw [mono le]
  have count_eq : windowCount q s n μ = Finset.card {i : Fin n | μ ∈ J i} := by
    simp only [windowCount, Finset.sum_apply, indicator_apply, Finset.card_filter, Pi.one_apply]
    rw [← Finset.sum_range fun i => if μ ∈ J i then 1 else 0]
    obtain small | large := le_or_gt μ (q * l 0)
    ·
      simp [J, l, small.trans (right zero_le)]
    ·
      have left {i} (le : i ≤ n - 1) : l i < μ := by
        nlinarith [(windowLeftEnd_mem hs le).2, (windowLeftEnd_mem hs (n := n) zero_le).1]
      rw [← Finset.sum_range_reflect]
      exact Finset.sum_congr rfl fun i hi => by
        simp [J, l, left (Nat.sub_le ..), left (i := i) (by grind)]
  obtain lt | le := lt_or_ge j n
  ·
    have nested {i i'} (le : i ≤ i') : J i' ⊆ J i := Ioc_subset_Ioc (mono le) (right (by omega))
    have reverse : l (n - 1 - j) = 9 / 8 * s - s / 8 * (j / (n - 1 : ℕ)) := by
      unfold l
      rw [windowLeftEnd, Nat.cast_sub (by omega), sub_div, div_self (mod_cast by omega)]
      ring
    rw [count_eq, and_iff_right lt, ← reverse]
    exact Fin.lt_card_filter_univ_iff_apply_of_imp (j := ⟨j, lt⟩) _ fun _ _ le => nested le (a := μ)
  ·
    simpa [le.not_gt] using ((isIndicatorSum_windowCount hs).apply_le μ).trans le

theorem mul_trapezoid_le_windowCount (hn : 1 < n) (μ : ℝ) :
    (n - 1) * trapezoid q (μ / s) ≤ windowCount q s n μ := by
  set j := windowCount q s n μ
  let x : ℝ := j / (n - 1 : ℕ)
  have pos : (0 : ℝ) < (n - 1 : ℕ) := mod_cast by omega
  have edge : 1 ≤ x ∨ μ / s ≤ 1 + x / 8 ∨ q * (9 / 8 - x / 8) < μ / s := by
    by_contra! ⟨lt, left, right⟩
    have few : j < n - 1 := mod_cast (div_lt_one pos).1 lt
    exact lt_irrefl j ((lt_windowCount_iff hs hn.ne' (by linarith)).2
      ⟨by omega, by linarith [(lt_div_iff₀ hs).1 left], by linarith [(div_le_iff₀ hs).1 right]⟩)
  obtain ⟨c, subset⟩ : ∃ c, {l ∈ Ioc 1 (9 / 8) | μ / s ∈ Ioc l (q * l)} ⊆ Ioc c (c + x / 8) := by
    obtain all | early | late := edge
    · exact ⟨1, fun l ⟨hl, _⟩ => ⟨hl.1, by linarith [hl.2]⟩⟩
    · exact ⟨1, fun l ⟨hl, hμ⟩ => ⟨hl.1, hμ.1.le.trans early⟩⟩
    · exact ⟨9 / 8 - x / 8, fun l ⟨hl, hμ⟩ =>
        ⟨lt_of_mul_lt_mul_left (late.trans_le hμ.2) (by positivity), by simpa using hl.2⟩⟩
  rw [← Nat.cast_pred (by omega), ← le_div_iff₀' pos]
  calc trapezoid q (μ / s) ≤ 8 * volume.real (Ioc c (c + x / 8)) := by
        grw [trapezoid, measureReal_mono subset measure_Ioc_lt_top.ne]
    _ = x := by simp [show 0 ≤ x / 8 by positivity, field]
