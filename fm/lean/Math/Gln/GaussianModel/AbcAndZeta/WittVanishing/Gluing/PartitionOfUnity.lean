import Gln.ForMathlib.NumberField.Place.TorusLocalHeight
import Gln.GaussianModel.AbcAndZeta.WittVanishing.Atlas.OrderWithModulus
import Gln.ForMathlib.NumberField.House.BallSize
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Real Function

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {η : Type} [Fintype η] {B : ℝ}

namespace OrderWithModulus

variable (R : OrderWithModulus F)

theorem exists_projective_coordinates [HasBasesInIntervals F] (x : η → F)
    (le : affineLogHeight x + 2 * R.minkowskiThreshold ≤ B) :
    ∃ y : Option η → 𝓞 F, y none ≠ 0 ∧ ∀ o, y o = o.elim 1 x * y none ∧ y o ∈ R.logHouseBall B := by
  obtain ⟨c, y, c_ne, hy⟩ := exists_integral_house_le fun o : Option η ↦ o.elim 1 x
  choose y_eq y_le using hy
  obtain ⟨m, m_ne, m_le, mul_mem⟩ := R.exists_ne_zero_mul_mem
  have size_le (o) : logHouse (y o) ≤ affineLogHeight x + R.minkowskiThreshold :=
    logHouse_le_of_house_le (by positivity [affineLogHeight_nonneg x, R.one_le_minkowskiThreshold])
      (by grw [y_le, R.logDegreeRootDiscr_le_minkowskiThreshold, affineLogHeight])
  refine ⟨fun o ↦ m * y o, mul_ne_zero m_ne ?_, fun o ↦ ⟨?_, mul_mem _, ?_⟩⟩
  · simpa [← RingOfIntegers.coe_eq_zero_iff, y_eq]
  · simp only [map_mul, y_eq, Option.elim_none]
    ring
  · linarith [logHouse_mul_le m (y o), size_le o]

variable {R} in
theorem IsNear.of_abs_sub_le {τ : ℝ} {z z' : F} {W : 𝓞 F} (hW : W ∈ R.logHouseBall B) :
    ∀ {v : Place F},
    R.IsNear τ z v → v.abs (z' - W * z) ≤ exp (v.arch * (B + τ) - R.modulusSize v) →
      R.IsNear (B + τ + 1) z' v
  | .infinite w, (near : w z ≤ exp τ), close =>
    have W_le : w W ≤ exp B := (w.le_house _).trans (Subring.house_le_of_mem_logHouseBall hW)
    calc w z' ≤ w (z' - W * z) + w W * w z := by simpa using! w.1.add_le (z' - W * z) (W * z)
      _ ≤ exp (B + τ) + exp B * exp τ := by grw [W_le, near, show w _ ≤ _ by simpa using close]
      _ ≤ exp (B + τ + 1) := by grw [← exp_add, ← mul_two, exp_one_gt_two, ← exp_add]
  | .finite v, ⟨y, hy, near⟩, close => ⟨W * y, mul_mem hW.1 hy, by
    grw [show z' - (W * y : 𝓞 F) = z' - W * z + W * (z - y) by simp [mul_sub],
      Place.isNonarchimedean_abs_finite v _ _, close, map_mul, near,
      Place.abs_finite_le_one_of_isIntegral v W.isIntegral_coe]
    simp⟩

theorem exists_sum_eq_abs_sub_le [HasBasesInIntervals F] {r : Place F → ℝ}
    (finite : HasFiniteSupport r) (mem : ∀ v, r v ∈ v.valueGroup)
    (volume : R.minkowskiThreshold ≤ placeAverage r) {Φ : Type} [Fintype Φ] (chart : Place F → Φ)
    (q : F) : ∃ N : Φ → F, ∑ f, N f = q ∧ (∀ f ∉ Set.range chart, N f = 0) ∧ ∀ f (v : Place F),
      v.abs (N f - {v | chart v = f}.indicator (fun _ ↦ q) v) ≤
        exp (v.arch * Fintype.card Φ) * exp (r v - R.modulusSize v) := by
  classical
  let b (f) := {v | chart v = f}.indicator fun _ ↦ q
  have approx (f) : ∃ a, (f ∉ Set.range chart → a = 0) ∧
      ∀ v : Place F, v.abs (a - b f v) ≤ exp (r v - R.modulusSize v) := by
    by_cases chosen : f ∈ Set.range chart
    · simpa only [chosen, not_true, false_implies, true_and] using
        R.strong_approximation finite mem volume ..
    · exact ⟨0, fun _ ↦ rfl, fun v ↦ by simp [b, show chart v ≠ f by grind, exp_nonneg]⟩
  choose a zero near using approx
  let f₀ := chart (.infinite (Classical.arbitrary _))
  let others := Finset.univ.erase f₀
  refine ⟨update a f₀ (q - ∑ f ∈ others, a f), ?_, by grind, fun f v ↦ ?_⟩
  · simp [Finset.sum_update_of_mem, Finset.sdiff_singleton_eq_erase, others]
  obtain rfl | ne := eq_or_ne f f₀
  ·
    have centres : ∑ f, b f v = q := by simp [b, Set.indicator_apply]
    have error_eq : q - ∑ f ∈ others, a f - b f₀ v = -∑ f ∈ others, (a f - b f v) := by
      simp [others, centres, sub_right_comm]
    grw [update_self, error_eq, v.abs.map_neg,
      v.abs_sum_le_card_pow_arch_mul (exp_nonneg _) fun f _ ↦ near f v, Finset.card_le_univ,
      v.pow_arch_le_exp (by positivity) ((lt_add_one _).le.trans (add_one_le_exp _))]
  · grw [update_of_ne ne, near, ← one_le_exp (x := _ * _) (by positivity), one_mul]

theorem exists_partition_of_unity [HasBasesInIntervals F] {Φ : Type} [Fintype Φ]
    (chart : Place F → Φ) {z : Φ → η → F} {τ : η → ℝ}
    (near : ∀ v l, R.IsNear (τ l) (z (chart v) l) v) {W : 𝓞 F} (hW : W ∈ R.logHouseBall B)
    (large : ∀ l,
      Fintype.card Φ + (R.minkowskiThreshold + 2 * ∑ i, absLogHeight₁ (uncurry z i)) ≤ B + τ l) :
    ∃ N : Φ → F, ∑ f, N f = W ∧ (∀ f ∉ Set.range chart, N f = 0) ∧
      ∀ f l, ∃ y ∈ R.logHouseBall (B + τ l + 1), y = N f * z f l := by
  let pole := torusLocalHeight (uncurry z)
  let b := R.minkowskiThreshold + placeAverage pole
  obtain ⟨N, sum_eq, unused, close⟩ := R.exists_sum_eq_abs_sub_le (r := fun v ↦ v.arch * b - pole v)
    (by fun_prop) (fun v ↦ sub_mem (by simp) (sum_mem (by simp)))
    (by rw [placeAverage_sub, placeAverage_arch_mul, add_sub_cancel_right]) chart W
  refine ⟨N, sum_eq, unused, fun f l ↦ ?_⟩
  have le : Fintype.card Φ + b ≤ B + τ l := by
    simpa only [b, pole, placeAverage_torusLocalHeight] using large l
  have nonneg : 0 ≤ B + τ l + 1 := by
    grw [← large l]
    positivity [R.one_le_minkowskiThreshold, Finset.sum_nonneg (s := .univ) fun i _ ↦
      absLogHeight₁_nonneg (uncurry z i)]
  refine R.exists_mem_houseBall_of_forall_isNear nonneg fun v ↦ ?_
  have z_le : v.abs (z f l) ≤ exp (pole v) :=
    le_exp_of_log_le (le_of_abs_le (abs_log_le_torusLocalHeight (uncurry z) v (f, l)))
  have product_le := calc v.abs ((N f - {v | chart v = f}.indicator (fun _ ↦ (W : F)) v) * z f l)
    _ ≤ exp (v.arch * Fintype.card Φ) * exp (v.arch * b - pole v - R.modulusSize v) *
        exp (pole v) := by grw [map_mul, close, z_le]
    _ ≤ exp (v.arch * (B + τ l) - R.modulusSize v) := by
      grw [← le, ← exp_add, ← exp_add]
      exact le_of_eq (by ring_nf)
  obtain rfl | ne := eq_or_ne (chart v) f
  ·
    exact (near v l).of_abs_sub_le hW (by simpa [sub_mul] using product_le)
  ·
    refine .of_abs_le ?_
    grw [← zero_le_one]
    simpa [ne] using product_le

end OrderWithModulus

end WittVanishing
